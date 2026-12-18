#include <string>
#include <iostream>
#include <sstream>
#include <vector>
#include <array>
#include <limits> // numeric_limits
#include <cmath>
#include <algorithm>
#include <set>
#include <queue>
#include <iterator>
#include <chrono> // measure time
#include <bitset>
#include <map>

using Carrier = std::bitset<121>; // 11 x 11 cells
using namespace std;

// Optimisation Variables
#ifndef BENCH_ENABLED
#define BENCH_ENABLED 0
#endif

std::chrono::steady_clock::time_point start;
std::chrono::steady_clock::time_point finish;
int counter = 0;
constexpr bool measure = BENCH_ENABLED;

const int MAX_K_CELLS_GLANCE = 4; // 11*11 = 121 cells max
// const int MAX_CARRIERS = 8;
const int MAX_OR_RECURS = 4;
const int MAX_CARRIER_SIZE = 8;

const double INFTY = numeric_limits<double>::infinity(); // so that a + infty = infty
const int MAX_ITERATIONS_KIRCHOFF = 3012;
const int MAX_DEPTH = 2;

// I - Y coord, J - X coord
const int CONST_NEIGHBOURS_I[] = {-1, -1, 0, 1, 1, 0}; // for iterating through neighbours
const int CONST_NEIGHBOURS_J[] = {0, 1, 1, 0, -1, -1};
// used for HSearch
const pair<int, int> EDGE1 = {-1, -1}; // first edge:  top or left (source)
const pair<int, int> EDGE2 = {-2, -2}; // second edge: bottom or right (sink)

const int MIDTURN = 40;
const vector<pair<int, int>> noSwap = {
    {0,0}, {0,1}, {0,2}, {0,3}, {0,4}, {0,5}, {0,6}, {0,7}, {0,8}, {0,9},
    {1,0}, {1,1}, {1,2}, {1,3}, {1,4}, {1,5}, {1,6}, {1,7}, {1,8},
    {2,0}, {2,10},
    {8,0}, {8,10},
    {9,2}, {9,3}, {9,4}, {9,5}, {9,6}, {9,7}, {9,8}, {9,9}, {9,10},
    {10,1}, {10,2}, {10,3}, {10,4}, {10,5}, {10,6}, {10,7}, {10,8}, {10,9}, {10,10} };

const double R_VC = 0.2;

enum ConnectionType
{
    VC,
    VSC
};

struct connection
{
    int index;
    pair<int, int> e1;
    pair<int, int> e2; // both ends, in size x size coordinate system
    Carrier carrier;
    bool active; // is connection active or erased
    ConnectionType type;
};

struct hSearchState
{
    char colour;
    vector<connection> allConnections; // all connections
    vector<vector<int>> carrierByCell; // refer to connection id by element in a carrier
    vector<vector<int>> VC;            // virtual connections with one of endpoints as [i][j] cell
    vector<vector<int>> VSC;           // virtual semi-connection with one of endpoints as [i][j] cell
    vector<int> queue;
    int winningVC = -1; // -1 = no winning VC present
};

class HAgent
{
private:
    char colour; // 'R' or 'B'
    int turn;    // number of move
    int size;    // default 11
    vector<string> board;
    hSearchState hStateOursCurrent;
    hSearchState hStateOppsCurrent;

    string pairToStr(pair<int, int> move)
    {
        return to_string(move.first) + "," + to_string(move.second);
    }

    char oppOf(char c) { return c == 'R' ? 'B' : 'R'; } // small helper
    int indConv(int i, int j) { return i * size + j; }  // convert from 2D to 1D coord system 11x11 -> 121x1

    int coordEncode(pair<int, int> p) // get coordinates correctly encoded for VC and VSC arrays
    {
        if (p == EDGE1)
            return this->size * this->size;
        if (p == EDGE2)
            return this->size * this->size + 1;
        return indConv(p.first, p.second);
    }

    // bool isSubset(const Carrier &A, const Carrier &B) // Check if A \subseteq B
    //{
    //    return includes(B.begin(), B.end(), A.begin(), A.end());
    //}

    pair<int, int> otherEnd(const connection &c, pair<int, int> a) // get other end of connection
    {
        return (c.e1 == a) ? c.e2 : c.e1;
    }

    bool isDisjoint(const Carrier &A, const Carrier &B) // check if to sets are disjoint
    {
        // const Carrier &small = (A.count() < B.count()) ? A : B;
        // const Carrier &big = (A.count() < B.count()) ? B : A;
        // for (int x : small)
        //{
        //     if ((big.test(x))) // there is element in smaller set such that it is present in a bigger one
        //         return false;
        // }
        // return true;
        return (A & B).none();
    }

    bool addConnection(hSearchState &state, pair<int, int> e1, pair<int, int> e2, const Carrier &carrier, bool isVC)
    {
        if (carrier.count() > MAX_CARRIER_SIZE)
        {
            return false;
        }
        int newConnectionID = state.allConnections.size();
        bool removedAny = false;
        if (isVC)
        {
            for (int i : state.VC[coordEncode(e1)]) // enough to iterate through only 1 end
            {
                connection &conn = state.allConnections[i];
                if ((!conn.active) || (otherEnd(conn, e1) != e2))
                    continue; // skip if other end isnt the same

                if ((conn.carrier & ~carrier).none())
                { // there exists more minimal VC connection
                    return false;
                }
                else if ((carrier & ~conn.carrier).none())
                {                        // new VC has smaller carrier than previous VC
                    conn.active = false; // remove old connection
                    removedAny = true;
                }
            }
            // remove dead connections
            if (removedAny)
            {
                auto &list = state.VC[coordEncode(e1)];
                list.erase(std::remove_if(list.begin(), list.end(),
                                          [&](int id)
                                          { return !state.allConnections[id].active; }),
                           list.end());
            }
            // add to VC
            state.VC[coordEncode(e1)].push_back(newConnectionID);
            state.VC[coordEncode(e2)].push_back(newConnectionID);
            state.queue.push_back(newConnectionID);
            // check if previously there was VSC
            for (int i : state.VSC[coordEncode(e1)]) // enough to iterate through only 1 enc
            {
                connection &conn = state.allConnections[i];
                if ((conn.active) && (otherEnd(conn, e1) == e2) && (conn.carrier == carrier))
                {
                    conn.active = false; // remove
                    removedAny = true;
                }
            }
        }
        else
        {
            for (int i : state.VSC[coordEncode(e1)]) // enough to iterate through only 1 enc
            {
                connection &conn = state.allConnections[i];
                if ((!conn.active) || (otherEnd(conn, e1) != e2))
                    continue; // skip if other end isnt the same

                if ((conn.carrier & ~carrier).none())
                { // there exists more minimal VC connection
                    return false;
                }
                else if ((carrier & ~conn.carrier).none())
                {                        // new VC has smaller carrier than previous VC
                    conn.active = false; // remove old connection
                    removedAny = true;
                }
            }
            // remove dead connections
            if (removedAny)
            {
                auto &list = state.VSC[coordEncode(e1)];
                list.erase(std::remove_if(list.begin(), list.end(),
                                          [&](int id)
                                          { return !state.allConnections[id].active; }),
                           list.end());
            }
            // add to VSC
            state.VSC[coordEncode(e1)].push_back(newConnectionID);
            state.VSC[coordEncode(e2)].push_back(newConnectionID);
        }
        state.allConnections.push_back({newConnectionID, e1, e2, carrier, true, isVC ? VC : VSC}); // active by default

        for (int cell = 0; cell < this->size * this->size; ++cell) // add to connection lookup table by cell in a carrier
            if (carrier.test(cell))
                state.carrierByCell[cell].push_back(newConnectionID);

        return true;
    }

    int hasWinningVC(const hSearchState &state) // check if both sides are connected
    {
        if ((state.winningVC != -1) && (state.winningVC < state.allConnections.size()) && (state.allConnections[state.winningVC].active))
            return state.winningVC;

        for (int i : state.VC[coordEncode(EDGE1)])
        {
            const connection &conn = state.allConnections[i];
            if (conn.active && otherEnd(conn, EDGE1) == EDGE2)
                return conn.index;
        }
        return -1; // false
    }

    bool inCarrier(pair<int, int> p, const Carrier &c)
    {
        return (!(p == EDGE1 || p == EDGE2) && c.test(indConv(p.first, p.second)));
    }

    void buildHState(hSearchState &hStateOurs, hSearchState &hStateOpp, vector<string> &assumeBoard)
    {
        hStateOurs.colour = this->colour;
        hStateOurs.allConnections.clear();
        hStateOurs.carrierByCell.assign(this->size * this->size, {});
        hStateOurs.VC.assign(this->size * this->size + 2, {}); // +2 for EDGE1 and EDGE2
        hStateOurs.VSC.assign(this->size * this->size + 2, {});
        hStateOurs.queue.clear();
        hStateOurs.winningVC = -1;

        hStateOpp.colour = oppOf(this->colour);
        hStateOpp.allConnections.clear();
        hStateOpp.carrierByCell.assign(this->size * this->size, {});
        hStateOpp.VC.assign(this->size * this->size + 2, {}); // +2 for EDGE1 and EDGE2
        hStateOpp.VSC.assign(this->size * this->size + 2, {});
        hStateOpp.queue.clear();
        hStateOpp.winningVC = -1;

        bool topBottom = (this->colour == 'R');

        int neigh_i;
        int neigh_j; // for keepeng neighbour ind

        for (int i = 0; i < this->size; ++i)
        {
            for (int j = 0; j < this->size; ++j)
            {
                for (int neigh_ind = 0; neigh_ind < 6; ++neigh_ind)
                { // iterate through neighbouring cells to add a wire
                    neigh_i = i + CONST_NEIGHBOURS_I[neigh_ind];
                    neigh_j = j + CONST_NEIGHBOURS_J[neigh_ind];
                    if (!((neigh_i >= 0) && (neigh_i < this->size) && (neigh_j >= 0) && (neigh_j < this->size))) // out of bounds check
                        continue;
                    if (indConv(neigh_i, neigh_j) < indConv(i, j)) // skip if these 2 cells were looked at
                        continue;
                    if ((assumeBoard[i][j] != oppOf(this->colour)) && (assumeBoard[neigh_i][neigh_j] != oppOf(this->colour)))
                    { // if both cells are ours or empty
                        // add neighbouring cells as VC
                        addConnection(hStateOurs, {i, j}, {neigh_i, neigh_j}, {}, true);
                    }
                    // same thing as above but for opponent
                    if ((assumeBoard[i][j] != this->colour) && (assumeBoard[neigh_i][neigh_j] != this->colour))
                    {
                        addConnection(hStateOpp, {i, j}, {neigh_i, neigh_j}, {}, true);
                    }
                }
                // add edges to our connections
                int pos = topBottom ? i : j;
                if (assumeBoard[i][j] != oppOf(this->colour)) // current cell is not filled by opponent
                {
                    if (pos == 0)
                        addConnection(hStateOurs, {i, j}, EDGE1, {}, true);
                    if (pos == size - 1)
                        addConnection(hStateOurs, {i, j}, EDGE2, {}, true);
                }

                // same for the opponent
                pos = topBottom ? j : i; // Mirrored for opponent
                if (assumeBoard[i][j] != this->colour)
                {
                    if (pos == 0)
                        addConnection(hStateOpp, {i, j}, EDGE1, {}, true);
                    if (pos == size - 1)
                        addConnection(hStateOpp, {i, j}, EDGE2, {}, true);
                }
            }
        }
    }

    void runHState(hSearchState &state, vector<string> &assumeBoard)
    {
        // iterating though new VC
        int queue_it = 0;
        while (queue_it < state.queue.size())
        {
            int ind = state.queue[queue_it];
            queue_it += 1;
            connection conn = state.allConnections[ind];
            if (!conn.active)
                continue;
            const Carrier c1 = conn.carrier;
            for (int end_no = 0; end_no < 2; ++end_no)
            { // we need to check new VCs

                pair<int, int> g = (end_no == 0) ? conn.e1 : conn.e2;  // shared end
                pair<int, int> g1 = (end_no == 0) ? conn.e2 : conn.e1; // the other end (g_2 or g_1 respectively in prototype)

                vector<int> adjacentConnections = state.VC[coordEncode(g)]; // get vector of VCs that share the same end
                for (int ind2 : adjacentConnections)
                {
                    if (ind == ind2) // check if g_1 \neq g_2
                        continue;

                    connection conn2 = state.allConnections[ind2];

                    if (!conn2.active)
                        continue;

                    pair<int, int> g2 = otherEnd(conn2, g); // get other end
                    const Carrier &c2 = conn2.carrier;
                    if (c2.count() + c1.count() > MAX_CARRIER_SIZE)
                    {
                        continue;
                    }

                    if (g1 == g2) // same pair
                        continue;

                    if (!isDisjoint(c1, c2))
                        continue;

                    if (inCarrier(g2, c1) || inCarrier(g1, c2))
                        continue;
                    // Then apply AND deduction rule
                    Carrier u = c1 | c2; // c_1 \cup c_2

                    if ((g == EDGE1 || g == EDGE2) || (assumeBoard[g.first][g.second] == state.colour))
                    {
                        int res = addConnection(state, g1, g2, u, true); // if our colour in the middle -> new VC
                    }
                    else if (assumeBoard[g.first][g.second] == '0')
                    {
                        u.set(indConv(g.first, g.second)); // through empty g: VSC on c_1 \cup {g} \cup c_2
                        int res = addConnection(state, g1, g2, u, false);
                        if (res)
                        {                       // if update was successful, apply OR and AND recursively
                            vector<Carrier> SC; // the other active VSCs SC(g1, g2) - g2
                            for (int ind3 : state.VSC[coordEncode(g1)])
                            {
                                const connection &conn3 = state.allConnections[ind3];
                                if ((conn3.active && otherEnd(conn3, g1) == g2) && (conn3.carrier != u))
                                    SC.push_back(conn3.carrier);
                            }
                            applyORDeduction(state, SC, g1, g2, u, u, 1);
                        }
                    }
                }
            }
        }
        state.queue.clear(); // reset queue
    }

    void applyORDeduction(hSearchState &state, const vector<Carrier> &SC, pair<int, int> g1, pair<int, int> g2, const Carrier &U, const Carrier &I, int recursiveCallNo)
    {
        // U - union, I - intersection
        if (recursiveCallNo >= MAX_OR_RECURS)
            return;

        for (int i = recursiveCallNo - 1; i < SC.size(); i++)
        {
            const Carrier &sc1 = SC[i];

            Carrier u1 = U | sc1;
            if (u1.count() > MAX_CARRIER_SIZE)
            {
                continue;
            }
            // u1.set(sc1.begin(), sc1.end()); // U \cup sc1

            Carrier i1 = I & sc1;

            if (i1.none()) // OR deduction rule
                addConnection(state, g1, g2, u1, true);
            else
                applyORDeduction(state, SC, g1, g2, u1, i1, recursiveCallNo + 1);
        }
    }

    bool isNeighbour(pair<int, int> g1, pair<int, int> g2)
    {
        for (int k = 0; k < 6; ++k)
            if (g1.first + CONST_NEIGHBOURS_I[k] == g2.first && g1.second + CONST_NEIGHBOURS_J[k] == g2.second)
                return true;
        return false;
    }

    void extraWiresHSearch(hSearchState &state, vector<vector<pair<int, double>>> &extra, const vector<vector<double>> &r, vector<double> &srcR, vector<double> &sinkR, const vector<string> &assumeBoard)
    {
        extra.assign(this->size * this->size, {});
        srcR.assign(this->size * this->size, INFTY);
        sinkR.assign(this->size * this->size, INFTY);
        vector<vector<bool>> done(this->size * this->size, vector<bool>(this->size * this->size, false)); // one wire per pair

        for (int cell = 0; cell < this->size * this->size; ++cell)
        {
            for (int ind : state.VC[cell])
            {
                const connection &conn = state.allConnections[ind];
                if (!conn.active)
                    continue;

                pair<int, int> g1 = conn.e1;
                pair<int, int> g2 = conn.e2;
                if (g1 == EDGE1 || g1 == EDGE2)
                    swap(g1, g2); // cell end first
                if (g1 == EDGE1 || g1 == EDGE2)
                    continue; // edge-edge
                if ((!((g1 == EDGE1 || g1 == EDGE2) || (assumeBoard[g1.first][g1.second] == state.colour))) || (!((g2 == EDGE1 || g2 == EDGE2) || (assumeBoard[g2.first][g2.second] == state.colour))))
                    continue; // dont bother with empty-empty

                int g1Ind = indConv(g1.first, g1.second);
                if (g2 == EDGE1 || g2 == EDGE2)
                {
                    double R = r[g1.first][g1.second] + R_VC;
                    if (g2 == EDGE1)
                        srcR[g1Ind] = min(srcR[g1Ind], R);
                    else
                        sinkR[g1Ind] = min(sinkR[g1Ind], R);
                    continue;
                }
                if (isNeighbour(g1, g2))
                    continue; // already a normal wire

                int g2Ind = indConv(g2.first, g2.second);
                if (done[g1Ind][g2Ind])
                    continue;
                done[g1Ind][g2Ind] = done[g2Ind][g1Ind] = true;
                double R = r[g1.first][g1.second] + r[g2.first][g2.second] + R_VC;
                extra[g1Ind].push_back({g2Ind, R});
                extra[g2Ind].push_back({g1Ind, R});
            }
        }
    }

    // double calculateVoltageHeuristic(vector<string> &assumeBoard, bool useHSearch = true) // higher value => better for us!
    double calculateVoltageHeuristic(vector<string> &assumeBoard, hSearchState &hsOurs, hSearchState &hsOpp) // higher value => better for us!
    {
        if constexpr (measure)
            ++counter;
        // Physics: I - current, \phi - potentg1Indl, V=\phi_1 - \phi_2 - voltage , R - resistance
        // This heuristic calculates resistance in circuit (between edges that we need to connect) taking into the account empty cells and opponent cells

        bool oursTopBottom = (colour == 'R'); // what we are trying to connect

        // From out perspective: empty => 1, ours => 0 and opp => +infty
        vector<vector<double>> rOurs(this->size, vector<double>(this->size, 1.0));
        // From opp perspective: empty => 1, ours => +infty and opp => 0
        vector<vector<double>> rOpp(this->size, vector<double>(this->size, 1.0));

        for (int i = 0; i < this->size; ++i)
        {
            for (int j = 0; j < this->size; ++j)
            {
                if (assumeBoard[i][j] == this->colour)
                {
                    rOurs[i][j] = 0.0;
                    rOpp[i][j] = INFTY;
                }
                else if (assumeBoard[i][j] == oppOf(this->colour))
                {
                    rOurs[i][j] = INFTY;
                    rOpp[i][j] = 0.0;
                }
            }
        }
        vector<vector<pair<int, double>>> extraOurs(this->size * this->size), extraOpp(this->size * this->size);
        vector<double> srcROurs(this->size * this->size, INFTY), sinkROurs(this->size * this->size, INFTY);
        vector<double> srcROpp(this->size * this->size, INFTY), sinkROpp(this->size * this->size, INFTY);

        extraWiresHSearch(hsOurs, extraOurs, rOurs, srcROurs, sinkROurs, assumeBoard);
        extraWiresHSearch(hsOpp, extraOpp, rOpp, srcROpp, sinkROpp, assumeBoard);

        // if (useHSearch)
        // {
        //     hSearchState hsOurs, hsOpp;
        //     buildHState(hsOurs, hsOpp, assumeBoard);
        //     runHState(hsOurs, assumeBoard);
        //     runHState(hsOpp, assumeBoard);
        //     if (hasWinningVC(hsOurs))
        //         return 1e9; // proven win
        //     if (hasWinningVC(hsOpp))
        //         return -1e9; // proven loss
        //     extraWiresHSearch(hsOurs, extraOurs, rOurs, srcROurs, sinkROurs, assumeBoard);
        //     extraWiresHSearch(hsOpp, extraOpp, rOpp, srcROpp, sinkROpp, assumeBoard);
        // }

        // Neighbouring cells as wires
        // Calculate resistance of wires between cells by R_r(c_1, c_2) = R_r(c_1) + R_r(c_2)
        vector<vector<double>> wireROurs(this->size * this->size, vector<double>(this->size * this->size, -1.0));
        vector<vector<double>> wireROpp(this->size * this->size, vector<double>(this->size * this->size, -1.0)); // -1.0 \implies no connection

        int neigh_i;
        int neigh_j; // for keepeng neighbour ind

        for (int i = 0; i < this->size; ++i)
        {
            for (int j = 0; j < this->size; ++j)
            {
                for (int neigh_ind = 0; neigh_ind < 6; ++neigh_ind)
                { // iterate through neighbouring cells to add a wire
                    neigh_i = i + CONST_NEIGHBOURS_I[neigh_ind];
                    neigh_j = j + CONST_NEIGHBOURS_J[neigh_ind];
                    if (!((neigh_i >= 0) && (neigh_i < this->size) && (neigh_j >= 0) && (neigh_j < this->size))) // out of bounds check
                        continue;

                    if (wireROurs[indConv(i, j)][indConv(neigh_i, neigh_j)] == -1.0)
                    { // connection wasnt accounted for previously
                        wireROurs[indConv(i, j)][indConv(neigh_i, neigh_j)] = rOurs[i][j] + rOurs[neigh_i][neigh_j];
                        wireROpp[indConv(i, j)][indConv(neigh_i, neigh_j)] = rOpp[i][j] + rOpp[neigh_i][neigh_j];
                    }
                }
            }
        }

        // Estimate electric potential of each cell using Kirchoff laws + Ohm law iteratively
        // Initg1Indl guess 0.5 (between \phi = 1 and \phi = 0 (circuit source & sink))
        vector<vector<double>> invRSumOurs(this->size, vector<double>(this->size, 0.0));
        vector<vector<double>> invRSumOpp(this->size, vector<double>(this->size, 0.0));
        for (int i = 0; i < this->size; ++i)
        {
            for (int j = 0; j < this->size; ++j)
            {
                double sumOurs = 0.0; // \sum 1/R_i
                double sumOpp = 0.0;

                for (int neigh_ind = 0; neigh_ind < 6; ++neigh_ind)
                { // iterate through neighbouring cells to add a wire
                    neigh_i = i + CONST_NEIGHBOURS_I[neigh_ind];
                    neigh_j = j + CONST_NEIGHBOURS_J[neigh_ind];
                    if ((neigh_i >= 0) && (neigh_i < this->size) && (neigh_j >= 0) && (neigh_j < this->size))
                    { // out of bounds check
                        if (wireROurs[indConv(i, j)][indConv(neigh_i, neigh_j)] == -1)
                            continue; // no wire between two cells (just sanity check)

                        sumOurs += 1 / max(wireROurs[indConv(i, j)][indConv(neigh_i, neigh_j)], 1e-5); // avoid 1/0

                        sumOpp += 1 / max(wireROpp[indConv(i, j)][indConv(neigh_i, neigh_j)], 1e-5);
                    }
                }

                // Extra wires from H-search
                int ind = indConv(i, j);
                for (auto &e : extraOurs[ind])
                {
                    sumOurs += 1 / max(e.second, 1e-5);
                }
                for (auto &e : extraOpp[ind])
                {
                    sumOpp += 1 / max(e.second, 1e-5);
                }
                if (srcROurs[ind] != INFTY)
                {
                    sumOurs += 1 / max(srcROurs[ind], 1e-5);
                }
                if (sinkROurs[ind] != INFTY)
                {
                    sumOurs += 1 / max(sinkROurs[ind], 1e-5);
                }
                if (srcROpp[ind] != INFTY)
                {
                    sumOpp += 1 / max(srcROpp[ind], 1e-5);
                }
                if (sinkROpp[ind] != INFTY)
                {
                    sumOpp += 1 / max(sinkROpp[ind], 1e-5);
                }

                // Handle edges as cells
                int posOurs = oursTopBottom ? i : j; // what axis we are interested to determine connection to the side
                int posOpp = oursTopBottom ? j : i;

                if (assumeBoard[i][j] != oppOf(this->colour))
                { // connect either our colour cell or empty  cell
                    if (posOurs == 0)
                    {                                             // top or right respectively
                        double invR = 1 / max(rOurs[i][j], 1e-5); // r_R (c_1, c_2) = r_R(c_1) + r_R(c_2) but edge is our colour, therefore add 0
                        sumOurs += invR;
                    }
                    if (posOurs == this->size - 1)
                    { // bottom or left respectively
                        sumOurs += 1 / max(rOurs[i][j], 1e-5);
                        // no weightSumOurs update as other edge is set with potentg1Indl 0
                    }
                }
                if (assumeBoard[i][j] != this->colour)
                { // the same thing as above for opponent
                    if (posOpp == 0)
                    {
                        double invR = 1 / max(rOpp[i][j], 1e-5);
                        sumOpp += invR;
                    }
                    if (posOpp == this->size - 1)
                    {
                        sumOpp += 1 / max(rOpp[i][j], 1e-5);
                    }
                }
                invRSumOurs[i][j] = sumOurs;
                invRSumOpp[i][j] = sumOpp;
            }
        }

        vector<vector<double>> phiOurs(this->size, vector<double>(this->size, 0.5));
        vector<vector<double>> phiOpp(this->size, vector<double>(this->size, 0.5));
        for (int it = 0; it < MAX_ITERATIONS_KIRCHOFF; ++it)
        {
            // Go through each cell
            for (int i = 0; i < this->size; ++i)
            {
                for (int j = 0; j < this->size; ++j)
                {
                    double weightSumOurs = 0.0; // \sum (1/R_i * \phi_i)
                    double weightSumOpp = 0.0;

                    for (int neigh_ind = 0; neigh_ind < 6; ++neigh_ind)
                    { // iterate through neighbouring cells to add a wire
                        neigh_i = i + CONST_NEIGHBOURS_I[neigh_ind];
                        neigh_j = j + CONST_NEIGHBOURS_J[neigh_ind];
                        if ((neigh_i >= 0) && (neigh_i < this->size) && (neigh_j >= 0) && (neigh_j < this->size))
                        { // out of bounds check
                            if (wireROurs[indConv(i, j)][indConv(neigh_i, neigh_j)] == -1)
                                continue; // no wire between two cells (just sanity check)

                            weightSumOurs += 1 / max(wireROurs[indConv(i, j)][indConv(neigh_i, neigh_j)], 1e-5) * phiOurs[neigh_i][neigh_j];

                            weightSumOpp += 1 / max(wireROpp[indConv(i, j)][indConv(neigh_i, neigh_j)], 1e-5) * phiOpp[neigh_i][neigh_j];
                        }
                    }

                    // Extra wires from H-search
                    int ind = indConv(i, j);
                    for (auto &e : extraOurs[ind])
                    {
                        weightSumOurs += (1 / max(e.second, 1e-5)) * phiOurs[e.first / size][e.first % size];
                    }
                    for (auto &e : extraOpp[ind])
                    {
                        weightSumOpp += (1 / max(e.second, 1e-5)) * phiOpp[e.first / size][e.first % size];
                    }
                    if (srcROurs[ind] != INFTY)
                    {

                        weightSumOurs += 1 / max(srcROurs[ind], 1e-5);
                    }
                    if (srcROpp[ind] != INFTY)
                        weightSumOpp += 1 / max(srcROpp[ind], 1e-5);

                    // Handle edges as cells
                    int posOurs = oursTopBottom ? i : j; // what axis we are interested to determine connection to the side
                    int posOpp = oursTopBottom ? j : i;

                    if (assumeBoard[i][j] != oppOf(this->colour))
                    { // connect either our colour cell or empty  cell
                        if (posOurs == 0)
                        {                                             // top or right respectively
                            double invR = 1 / max(rOurs[i][j], 1e-5); // r_R (c_1, c_2) = r_R(c_1) + r_R(c_2) but edge is our colour, therefore add 0

                            weightSumOurs += invR * 1.0; // connected to our top edge => \phi = 1 of edge
                        }
                    }
                    if (assumeBoard[i][j] != this->colour)
                    { // the same thing as above for opponent
                        if (posOpp == 0)
                        {
                            double invR = 1 / max(rOpp[i][j], 1e-5);

                            weightSumOpp += invR * 1.0; // connected to our top edge => \phi = 1 of edge
                        }
                    }

                    // Calculate potentg1Indls
                    if (invRSumOurs[i][j] > 0)
                        phiOurs[i][j] = weightSumOurs / invRSumOurs[i][j];
                    if (invRSumOpp[i][j] > 0)
                        phiOpp[i][j] = weightSumOpp / invRSumOpp[i][j];
                }
            }
        }
        // Calculate final heuristic values by finding total ressistance by finding current V = IR (Ohm's law)
        // Set up one edge \phi_1 = 1, \phi_2 = 0 => total V = \phi_1 - \phi_2 = 1 => total R = 1/I
        double totalCurrentOurs = 0.0;
        double totalCurrentOpp = 0.0;
        for (int k = 0; k < this->size; ++k) // iterate through one of edges (top or left, with potentg1Indl 1)
        {
            int i = oursTopBottom ? 0 : k;
            int j = oursTopBottom ? k : 0; // index of cell (go either vertically or horizontally)

            if (assumeBoard[i][j] != oppOf(this->colour))
                totalCurrentOurs += (1.0 / max(rOurs[i][j], 1e-5)) * (1.0 - phiOurs[i][j]); // I = V/R = (1/R) * (\phi_1 - \phi_2) = (1/R) * (1- \phi_2)

            // Same as above but for opponent circuit
            i = oursTopBottom ? k : 0;
            j = oursTopBottom ? 0 : k;
            if (assumeBoard[i][j] != this->colour)
                totalCurrentOpp += (1.0 / max(rOpp[i][j], 1e-5)) * (1.0 - phiOpp[i][j]);
        }

        double ROurs = totalCurrentOurs > 0.0 ? (1.0 / totalCurrentOurs) : INFTY; // R = 1 / total I
        double ROpp = totalCurrentOpp > 0.0 ? (1.0 / totalCurrentOpp) : INFTY;

        // Heuristic = log R_opp/R_ours
        if (ROurs == INFTY)
            return -INFTY;
        if (ROpp == INFTY)
            return INFTY;
        return log(ROpp / ROurs); // less resistance => better -> we are trying to minimise our resistance and maximise opponents => higher better
    }

    void updateConnections(hSearchState &state, pair<int, int> coord, char moveCol, vector<string> &assumeBoard)
    {

        if (state.colour == moveCol)
        {
            //for (int i : state.carrierByCell[coordEncode(coord)])
			//	state.allConnections[i].carrier.reset(coordEncode(coord)); // reduce all carriers by that (only empty cells to remain)
            // the only possible change in conenction type is common end of two VCs is filled
            // queue (possibly) relevant VCs that might be combined via AND deduction rule
            // such that afterward runHState looks at them and does all necessary checks before adding them as new VC
            for (int i : state.VC[coordEncode(coord)])
            {
                if (state.allConnections[i].active)
                    state.queue.push_back(i);
            }

            runHState(state, assumeBoard);
            return;
        }

        // Remove any connection (VC or VSC) if opponent filled another end
        for (int ind : state.VC[coordEncode(coord)])
        {
            state.allConnections[ind].active = false;
        }
        for (int ind : state.VSC[coordEncode(coord)])
        {
            state.allConnections[ind].active = false;
        }

        vector<int> memberConnections = state.carrierByCell[coordEncode(coord)];
        // If cell is in VSC carrier, remove VSC as no winning strategy anymore
        bool removedAny = false;
        for (int i : memberConnections)
        {
            connection &conn = state.allConnections[i];
            if ((!conn.active) || (conn.type != VSC))
                continue;
            conn.active = false;
        }
        // If cell is in VC, downgrade to VSC (otherwise VC was not minimal)
        for (int i : memberConnections)
        {
            connection conn = state.allConnections[i]; // make copy
            if ((!conn.active) || (conn.type != VC))
                continue;

            state.allConnections[i].active = false; // remove old VC

            Carrier rest = conn.carrier;
            rest.reset(coordEncode(coord)); // carrier \ {c}

            if (addConnection(state, conn.e1, conn.e2, rest, false)) // add as VSC
            {
                vector<Carrier> SC;
                for (int ind : state.VSC[coordEncode(conn.e1)])
                {
                    const connection &c2 = state.allConnections[ind];
                    if (c2.active && otherEnd(c2, conn.e1) == conn.e2 && c2.carrier != rest)
                        SC.push_back(c2.carrier);
                }
                applyORDeduction(state, SC, conn.e1, conn.e2, rest, rest, 1);
            }
        }
        runHState(state, assumeBoard);
    }

    double minimax(vector<string> board, vector<pair<int, int>> choices, char colour, hSearchState ours, hSearchState opp, int depth, double a, double b, bool isMaxing)
    {
        if (this->turn < MIDTURN && depth >= 1)
            return calculateVoltageHeuristic(board, ours, opp);
        if (depth >= MAX_DEPTH)
            return calculateVoltageHeuristic(board, ours, opp);

        // Run for every valid move (empty cell) at depth 1
        multimap<double, pair<int, int>> scored;
        for (auto c : choices)
        {
            board[c.first][c.second] = colour;
            hSearchState o = ours, p = opp;
            updateConnections(o, c, colour, board);
            updateConnections(p, c, colour, board);
            scored.insert({calculateVoltageHeuristic(board, o, p), c});
            board[c.first][c.second] = '0';
        }

        vector<pair<int, int>> topK; // get topK

        // children would be leaves: their values are exactly these scores
        if (depth + 1 >= MAX_DEPTH)
            return isMaxing ? scored.rbegin()->first : scored.begin()->first;

        double best_val;
        if (isMaxing)
        {

            int i = 0;
            for (auto it = scored.rbegin(); it != scored.rend() && i < MAX_K_CELLS_GLANCE; ++it, ++i)
                topK.push_back(it->second);

            best_val = -INFTY;
            for (auto c : topK)
            {
                // get move
                // auto c = choices[i];
                int x = c.first;
                int y = c.second;

                // make move
                board[x][y] = colour;

                // remove from moves pool
                auto rest = choices;
                rest.erase(find(rest.begin(), rest.end(), c)); // rest.erase(rest.begin() + i);

                // update hSearchState
                hSearchState newOurs = ours;
                hSearchState newOpp = opp;
                updateConnections(newOurs, c, colour, board);
                updateConnections(newOpp, c, colour, board);

                // calculate minimax for new state
                double val = minimax(board, rest, oppOf(colour), newOurs, newOpp, depth + 1, a, b, !isMaxing);
                board[x][y] = '0'; // reset board back
                best_val = max(val, best_val);
                a = max(best_val, a);
                if (b <= a)
                    break;
            }
            return best_val;
        }
        else
        {
            int i = 0;
            for (auto it = scored.begin(); it != scored.end() && i < MAX_K_CELLS_GLANCE; ++it, ++i) // reverse order (take bottom K)
                topK.push_back(it->second);

            best_val = INFTY;
            for (auto c : topK)
            {
                // get move
                // auto c = choices[i];
                int x = c.first;
                int y = c.second;

                // make move
                board[x][y] = colour;

                // remove from moves pool
                auto rest = choices;
                rest.erase(find(rest.begin(), rest.end(), c)); // rest.erase(rest.begin() + i);

                // update hSearchState
                hSearchState newOurs = ours;
                hSearchState newOpp = opp;
                updateConnections(newOurs, c, colour, board);
                updateConnections(newOpp, c, colour, board);

                // calculate minimax for new state
                double val = minimax(board, rest, oppOf(colour), newOurs, newOpp, depth + 1, a, b, !isMaxing);
                board[x][y] = '0'; // reset board back
                best_val = min(val, best_val);
                b = min(best_val, b);
                if (b <= a)
                    break;
            }
            return best_val;
        }
    }

    pair<int, int> getMove(vector<string> board, vector<pair<int, int>> choices, char colour, hSearchState ours, hSearchState opp, int depth, double a, double b, bool isMaxing)
    {
        // Run heuristic for depth 1 for each cell and select top K
        multimap<double, pair<int, int>> scored; // sorted ascending by score

        for (auto c : choices)
        {
            board[c.first][c.second] = colour;
            hSearchState newOurs = ours;
            hSearchState newOpp = opp;
            updateConnections(newOurs, c, colour, board);
            updateConnections(newOpp, c, colour, board);
            scored.insert({calculateVoltageHeuristic(board, newOurs, newOpp), c});
            board[c.first][c.second] = '0';
        }
        vector<pair<int, int>> topK; // get topK
        int i = 0;
        for (auto it = scored.rbegin(); it != scored.rend() && i < MAX_K_CELLS_GLANCE; ++it, ++i)
            topK.push_back(it->second);

        double bestScore = -INFTY;
        pair<int, int> bestMove = topK[0];

        for (auto c : topK)
        {
            // auto c = choices[i];
            int x = c.first;
            int y = c.second;

            board[x][y] = colour;

            auto rest = choices;
            rest.erase(find(rest.begin(), rest.end(), c));

            hSearchState newOurs = ours;
            hSearchState newOpp = opp;
            updateConnections(newOurs, c, colour, board);
            updateConnections(newOpp, c, colour, board);

            double val = minimax(board, rest, oppOf(colour), newOurs, newOpp, depth + 1, a, b, !isMaxing);
            a = max(a, val);
            if (val > bestScore)
            {
                bestScore = val;
                bestMove = c;
            }
            board[x][y] = '0';
        }
        return bestMove;
    }

    pair<int, int> getOppFirstMove()
    {
        for (int i = 0; i < this->size; ++i)
        {
            for (int j = 0; j < this->size; ++j)
            {
                if (this->board[i][j] == 'R')
                    return { i, j };
            }
        }
        return { -1, -1 };
    }

    void makeMove() //(string boardIn)
    {
        // Note: this->board is now changed inside applyStone

        // string row; // for reading in
        // stringstream boardStream(boardIn);
        // int i = 0;
        // while (getline(boardStream, row, ','))
        // {
        //     if (row != board[i])
        //     {
        //         this->board[i] = row; // unsafe but faster
        //     }
        //     i += 1;
        // }

        if (this->turn == 2)
        {
            auto oppMove = getOppFirstMove();
            auto it = find(noSwap.begin(), noSwap.end(), oppMove);
            if (it != noSwap.end())
            {
                opp(this->colour);
                swap(hStateOursCurrent, hStateOppsCurrent);
                cout << pairToStr({ -1, -1 }) << endl;
                return;
            }
        }

        //if (this->turn == 3)
        //{
        //    auto oppMove = getOppFirstMove();
        //    pair<int, int> centre = { 5, 5 };
        //    if (oppMove != centre)
        //    {
        //        applyStone(centre, this->colour);
        //        cout << pairToStr(centre) << endl;
        //    }
        //    else
        //    {
        //        applyStone({ 6, 7 }, this->colour);
        //        cout << pairToStr({ 6, 7 }) << endl;
        //    }
        //    return;
        //}

        vector<pair<int, int>> choices; // store eligible moves

        // Check if our opponent has winning VC => strategy does not matter anymore, play by random within VC carrier and hope that opponent will make a mistake
        int res = hasWinningVC(this->hStateOppsCurrent);
        if (res != -1)
        {
            this->hStateOppsCurrent.winningVC = res;
            // chose random move within carrier (empty by the definition)
            for (int i = 0; i < size * size; ++i)
                if (this->hStateOppsCurrent.allConnections[res].carrier.test(i))
                    choices.push_back({i / size, i % size});

            pair<int, int> move = choices[rand() % choices.size()]; // pick randomly
            applyStone(move, colour);                               // keep board and H-search states in sync
            cout << pairToStr(move) << std::endl;
            return;
        }

        vector<string> assumeBoard = this->board; // working copy we can change

        // Check if we have winning VC => look only at its empty carrier and look at depth 3
        res = hasWinningVC(this->hStateOursCurrent);
        if (res != -1)
        {
            this->hStateOursCurrent.winningVC = res;
            // chose within carrier (all cells are empty by the definition)
            for (int i = 0; i < size * size; ++i)
                if (this->hStateOursCurrent.allConnections[res].carrier.test(i))
                    choices.push_back({i / size, i % size});
			
			pair<int, int> move;
			if ((choices.size() == 1) || (choices.size() == 2)){
				move = choices.at(0);
			} else {
				move = getMove(assumeBoard, choices, this->colour, this->hStateOursCurrent, this->hStateOppsCurrent, 0, -INFTY, INFTY, true);
			}
            applyStone(move, colour);
            cout << pairToStr(move) << std::endl;
            return;
        }

        for (int i = 0; i < this->size; ++i)
        {
            for (int j = 0; j < this->size; ++j)
            {
                if (this->board[i][j] == '0')
                {
                    choices.push_back({i, j});
                }
            }
        }

        if constexpr (measure)
        {
            counter = 0;
            start = std::chrono::steady_clock::now();
        }
        auto move = getMove(assumeBoard, choices, this->colour, this->hStateOursCurrent, this->hStateOppsCurrent, 0, -INFTY, INFTY, true);
        applyStone(move, colour);
        if constexpr (measure)
        {
            finish = std::chrono::steady_clock::now();
            std::chrono::duration<double> diff = finish - start;
            std::cerr << "Time elapsed: " << diff.count() << " s\n"
                      << "Evaluations: " << counter << "\n";
            if (counter > 0)
                std::cerr << "Time per evaluation: " << diff.count() / counter << " s\n";
        }
        cout << pairToStr(move) << std::endl;
    }

    void applyStone(pair<int, int> coord, char col) // update board and all connections correspondingly
    {
        this->board[coord.first][coord.second] = col;
        updateConnections(this->hStateOursCurrent, coord, col, board);
        updateConnections(this->hStateOppsCurrent, coord, col, board);
    }

    bool getCommand()
    {
        string msg;
        getline(cin, msg);
        if (msg.empty())
            return false;

        stringstream argstream(msg);
        string arg;
        array<string, 4> command;
        int i = 0;

        while (i < 4 && getline(argstream, arg, ';'))
        {
            command[i++] = arg;
        }
        string boardIn = command[2];
        this->turn = stoi(command[3]);

        if (command[0] == "START")
        {
            if (this->colour == 'R')
            {
                //applyStone({ 2, 1 }, this->colour);
                makeMove(); //(boardIn);
                //cout << pairToStr({ 2, 1 }) << endl;
            }
                
        }
        else if (command[0] == "CHANGE")
        {
            int commaPos = command[1].find(','); // x and y of the opponent move is in command[1] written as "x,y"
            int x = stoi(command[1].substr(0, commaPos));
            int y = stoi(command[1].substr(commaPos + 1));
            applyStone({x, y}, oppOf(this->colour)); // opponent made move by changing one cell
            makeMove();
        }
        else if (command[0] == "SWAP")
        {
            opp(this->colour);
            swap(hStateOursCurrent, hStateOppsCurrent); // swap structures around
            // buildHState(hStateOursCurrent, hStateOppsCurrent, board); // recalculate all connections as sides to connect change
            // runHState(hStateOursCurrent, board);
            // runHState(hStateOppsCurrent, board);
            makeMove(); //(boardIn);
        }
        else
            return false;

        return true;
    }

public:
    HAgent() : board(11, string(11, '0'))
    {
        this->colour = 'R';
        this->turn = 0;
        this->size = 11; // default
        this->hStateOppsCurrent.colour = colour;
        this->hStateOppsCurrent.colour = oppOf(colour);
        buildHState(hStateOursCurrent, hStateOppsCurrent, this->board);
        runHState(hStateOursCurrent, this->board);
        runHState(hStateOppsCurrent, this->board);
    }

    HAgent(char colour, int size)
        : colour(colour), turn(0), size(size),
          board(size, string(size, '0'))
    {
        this->hStateOppsCurrent.colour = colour;
        this->hStateOppsCurrent.colour = oppOf(colour);
        buildHState(hStateOursCurrent, hStateOppsCurrent, this->board);
        runHState(hStateOursCurrent, this->board);
        runHState(hStateOppsCurrent, this->board);
    }

    void opp(char &col)
    {
        if (col == 'R')
            col = 'B';
        else if (col == 'B')
            col = 'R';
        else
            col = '0';
    }

    void run()
    {
        while (true)
        {
            bool res = getCommand();
            if (!res)
                break;
        }
    }
};

int main(int argc, char *argv[])
{
    string instrcolour = argv[1];
    char incolour = instrcolour[0];
    string instrsize = argv[2];
    int insize = stoi(instrsize);
    HAgent agent(incolour, insize);
    agent.run();
    return 0;
}
