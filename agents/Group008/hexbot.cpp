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

using namespace std;

const int MAX_CARRIERS = 20;
const double INFTY = numeric_limits<double>::infinity(); // so that a + infty = infty
const int MAX_ITERATIONS_KIRCHOFF = 3012;
const int MAX_DEPTH = 1;

// I - Y coord, J - X coord
const int CONST_NEIGHBOURS_I[] = {-1, -1, 0, 1, 1, 0}; // for iterating through neighbours
const int CONST_NEIGHBOURS_J[] = {0, 1, 1, 0, -1, -1};
// used for HSearch
const pair<int, int> EDGE1 = {-1, -1}; // first edge:  top or left (source)
const pair<int, int> EDGE2 = {-2, -2}; // second edge: bottom or right (sink)

struct connection
{
    pair<int, int> e1;
    pair<int, int> e2; // both ends, in size x size coordinate system
    set<int> carrier;
    bool active; // is connection active or erased
};

struct hSearchState
{
    char colour;
    vector<connection> allConnections; // all connections
    vector<vector<int>> carrierByCell; // refer to connection id by element in a carrier
    vector<vector<int>> VC;            // virtual connections with one of endpoints as [i][j] cell
    vector<vector<int>> VSC;           // virtual semi-connection with one of endpoints as [i][j] cell
    vector<int> queue;
};

class HAgent
{
private:
    char colour; // 'R' or 'B'
    int turn;    // number of move
    int size;    // default 11
    vector<string> board;

    string pairToStr(pair<int, int> move)
    {
        return to_string(move.first) + "," + to_string(move.second);
    }

    char oppOf(char c) { return c == 'R' ? 'B' : 'R'; } // small helper
    int indConv(int i, int j) { return i * size + j; }  // convert from 2D to 1D coord system 11x11 -> 121x1

    int coordEncode(pair<int, int> p) // get coordinates correctly encoded for VC and VSC arrays
    {
        if (p == EDGE1)
            return size * size;
        if (p == EDGE2)
            return size * size + 1;
        return indConv(p.first, p.second);
    }

    bool isSubset(const set<int> &A, const set<int> &B) // Check if A \subseteq B
    {
        return includes(B.begin(), B.end(), A.begin(), A.end());
    }

    pair<int, int> otherEnd(const connection &c, pair<int, int> a) // get other end of connection
    {
        return (c.e1 == a) ? c.e2 : c.e1;
    }

    void addConnection(hSearchState &state, pair<int, int> e1, pair<int, int> e2, const set<int> &carrier, bool isVC)
    {
        int newConnectionID = state.allConnections.size();
        if (isVC)
        {
            for (int i : state.VC[coordEncode(e1)]) // enough to iterate through only 1 enc
            {
                connection &conn = state.allConnections[i];
                if (!conn.active || otherEnd(conn, e1) != e2)
                    continue; // skip if other end isnt the same

                if (isSubset(conn.carrier, carrier))
                { // there exists more minimal VC connection
                    return;
                }
                else if (isSubset(carrier, conn.carrier))
                {                        // new VC has smaller carrier than previous BC
                    conn.active = false; // remove old connection
                }
            }
            // add to VC
            state.VC[coordEncode(e1)].push_back(newConnectionID);
            state.VC[coordEncode(e2)].push_back(newConnectionID);
            state.queue.push_back(newConnectionID);
            // check if previously there was VSC
            for (int i : state.VSC[coordEncode(e1)]) // enough to iterate through only 1 enc
            {
                connection &conn = state.allConnections[i];
                if (conn.carrier == carrier)
                    conn.active = false; // remove
            }
        }
        else
        {
            for (int i : state.VSC[coordEncode(e1)]) // enough to iterate through only 1 enc
            {
                connection &conn = state.allConnections[i];
                if (!conn.active || otherEnd(conn, e1) != e2)
                    continue; // skip if other end isnt the same

                if (isSubset(conn.carrier, carrier))
                { // there exists more minimal VC connection
                    return;
                }
                else if (isSubset(carrier, conn.carrier))
                {                        // new VC has smaller carrier than previous BC
                    conn.active = false; // remove old connection
                }
                // add to VSC
                state.VSC[coordEncode(e1)].push_back(newConnectionID);
                state.VSC[coordEncode(e2)].push_back(newConnectionID);
            }
        }
        state.allConnections.push_back({e1, e2, carrier, true}); // active by default
        for (int cell : carrier)                                 // add to connection lookup table by cell in a carrier
            state.carrierByCell[cell].push_back(newConnectionID);
    }

    void buildHState(hSearchState &hStateOurs, hSearchState &hStateOpp, vector<string> &assumeBoard)
    {
        hStateOurs.colour = this->colour;
        hStateOurs.allConnections.clear();
        hStateOurs.carrierByCell.assign(size * size, {});
        hStateOurs.VC.assign(size * size + 2, {}); // +2 for EDGE1 and EDGE2
        hStateOurs.VSC.assign(size * size + 2, {});
        hStateOurs.queue.clear();

        hStateOpp.colour = oppOf(this->colour);
        hStateOpp.allConnections.clear();
        hStateOpp.carrierByCell.assign(size * size, {});
        hStateOpp.VC.assign(size * size + 2, {}); // +2 for EDGE1 and EDGE2
        hStateOpp.VSC.assign(size * size + 2, {});
        hStateOpp.queue.clear();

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

    double calculateVoltageHeuristicNaive(vector<string> &assumeBoard) // higher value => better for us!
    {
        // Physics: I - current, \phi - potential, V=\phi_1 - \phi_2 - voltage , R - resistance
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
        // Initial guess 0.5 (between \phi = 1 and \phi = 0 (circuit source & sink))
        vector<vector<double>> phiOurs(this->size, vector<double>(this->size, 0.5));
        vector<vector<double>> phiOpp(this->size, vector<double>(this->size, 0.5));
        for (int it = 0; it < MAX_ITERATIONS_KIRCHOFF; ++it)
        {
            // Go through each cell
            for (int i = 0; i < this->size; ++i)
            {
                for (int j = 0; j < this->size; ++j)
                {
                    double invRSumOurs = 0.0; // \sum 1/R_i
                    double invRSumOpp = 0.0;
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

                            invRSumOurs += 1 / max(wireROurs[indConv(i, j)][indConv(neigh_i, neigh_j)], 1e-5); // avoid 1/0
                            weightSumOurs += 1 / max(wireROurs[indConv(i, j)][indConv(neigh_i, neigh_j)], 1e-5) * phiOurs[neigh_i][neigh_j];

                            invRSumOpp += 1 / max(wireROpp[indConv(i, j)][indConv(neigh_i, neigh_j)], 1e-5);
                            weightSumOpp += 1 / max(wireROpp[indConv(i, j)][indConv(neigh_i, neigh_j)], 1e-5) * phiOpp[neigh_i][neigh_j];
                        }
                    }

                    // Handle edges as cells
                    int posOurs = oursTopBottom ? i : j; // what axis we are interested to determine connection to the side
                    int posOpp = oursTopBottom ? j : i;

                    if (assumeBoard[i][j] != oppOf(this->colour))
                    { // connect either our colour cell or empty  cell
                        if (posOurs == 0)
                        {                                             // top or right respectively
                            double invR = 1 / max(rOurs[i][j], 1e-5); // r_R (c_1, c_2) = r_R(c_1) + r_R(c_2) but edge is our colour, therefore add 0
                            invRSumOurs += invR;
                            weightSumOurs += invR * 1.0; // connected to our top edge => \phi = 1 of edge
                        }
                        if (posOurs == this->size - 1)
                        { // bottom or left respectively
                            invRSumOurs += 1 / max(rOurs[i][j], 1e-5);
                            // no weightSumOurs update as other edge is set with potential 0
                        }
                    }
                    if (assumeBoard[i][j] != this->colour)
                    { // the same thing as above for opponent
                        if (posOpp == 0)
                        {
                            double invR = 1 / max(rOpp[i][j], 1e-5);
                            invRSumOpp += invR;
                            weightSumOpp += invR * 1.0; // connected to our top edge => \phi = 1 of edge
                        }
                        if (posOpp == this->size - 1)
                        {
                            invRSumOpp += 1 / max(rOpp[i][j], 1e-5);
                        }
                    }

                    // Calculate potentials
                    if (invRSumOurs > 0) // update iff cell isnt isolated
                        phiOurs[i][j] = weightSumOurs / invRSumOurs;
                    if (invRSumOpp > 0)
                        phiOpp[i][j] = weightSumOpp / invRSumOpp;
                }
            }
        }
        // Calculate final heuristic values by finding total ressistance by finding current V = IR (Ohm's law)
        // Set up one edge \phi_1 = 1, \phi_2 = 0 => total V = \phi_1 - \phi_2 = 1 => total R = 1/I
        double totalCurrentOurs = 0.0;
        double totalCurrentOpp = 0.0;
        for (int k = 0; k < this->size; ++k) // iterate through one of edges (top or left, with potential 1)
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

    double minimax(vector<string> board, vector<pair<int, int>> choices, char colour, int depth, double a, double b, bool isMaxing)
    {
        if (depth = MAX_DEPTH)
        {
            return calculateVoltageHeuristicNaive(board);
        }

        double best_val;
        if (isMaxing)
        {
            best_val = -INFTY;
            for (int i = 0; i < choices.size(); ++i)
            {
                auto c = choices[i];
                int x = c.first;
                int y = c.second;
                board[x][y] = colour;
                auto rest = choices;
                rest.erase(rest.begin() + i);
                double val = minimax(board, rest, oppOf(colour), ++depth, a, b, !isMaxing);
                best_val = max(val, best_val);
                a = max(best_val, a);
                if (b <= a)
                    break;
            }
            return best_val;
        }
        else
        {
            best_val = INFTY;
            for (int i = 0; i < choices.size(); ++i)
            {
                auto c = choices[i];
                int x = c.first;
                int y = c.second;
                board[x][y] = colour;
                auto rest = choices;
                rest.erase(rest.begin() + i);
                double val = minimax(board, rest, oppOf(colour), ++depth, a, b, !isMaxing);
                best_val = min(val, best_val);
                b = min(best_val, b);
                if (b <= a)
                    break;
            }
            return best_val;
        }
    }

    pair<double, pair<int, int>> getMove(vector<string> board, vector<pair<int, int>> choices, char colour, int depth, double a, double b, bool isMaxing)
    {
        double bestScore = -INFTY;
        pair<int, int> bestMove = { -1, -1 };

        for (int i = 0; i < choices.size(); ++i)
        {
            auto c = choices[i];
            int x = c.first;
            int y = c.second;
            board[x][y] = colour;
            auto rest = choices;
            rest.erase(rest.begin() + i);
            double val = minimax(board, rest, oppOf(colour), ++depth, a, b, !isMaxing);
            if (val > bestScore)
            {
                bestScore = val;
                bestMove = c;
            }
            board[x][y] = '0';
        }
        return { bestScore, bestMove };
    }

    void makeMove(string boardIn)
    {
        string row; // for reading in
        stringstream boardStream(boardIn);
        int i = 0;
        while (getline(boardStream, row, ','))
        {
            if (row != board[i])
            {
                this->board[i] = row; // unsafe but faster
            }
            i += 1;
        }

        // Get viable moves
        vector<pair<int, int>> choices;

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

        vector<string> assumeBoard = this->board; // working copy we can change
        auto res = getMove(assumeBoard, choices, this->colour, 0, -INFTY, INFTY, true);
        //double bestScore = -INFTY;
        //pair<int, int> bestMove = {-1, -1};
        //for (int i = 0; i < this->size; ++i)
        //{
        //    for (int j = 0; j < this->size; ++j)
        //    {
        //        if (assumeBoard[i][j] != '0')
        //            continue;
        //
        //        assumeBoard[i][j] = this->colour;                           // place stone
        //        double score = calculateVoltageHeuristicNaive(assumeBoard); // higher = better
        //        if (score > bestScore)
        //        {
        //            bestScore = score;
        //            bestMove = {i, j};
        //        }
        //        assumeBoard[i][j] = '0'; // undo
        //    }
        //}
        cout << pairToStr(res.second) << std::endl;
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
                makeMove(boardIn);
        }
        else if (command[0] == "CHANGE")
        {
            makeMove(boardIn);
        }
        else if (command[0] == "SWAP")
        {
            opp(this->colour);
            makeMove(boardIn);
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
    }

    HAgent(char colour, int size)
        : colour(colour), turn(0), size(size),
          board(size, string(size, '0')) {}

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
    return 1;
}