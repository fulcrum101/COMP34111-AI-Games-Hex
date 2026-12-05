#include <string>
#include <iostream>
#include <sstream>
#include <vector>
#include <array>
using namespace std;

class HAgent {
private:
    char colour;
    int turn;
    int size;

    string pairToStr(pair<int, int> move)
    {
        return to_string(move.first) + "," + to_string(move.second);
    }

    void makeMove(string board)
    {
        if ((this->turn == 2) && (rand() % 2 == 1))
        {
            opp(this->colour);
            cout << "-1,-1" << std::endl;
            return;
        }

        string row;
        vector<string> rows;
        stringstream boardstream(board);
        while (getline(boardstream, row, ','))
        {
            rows.push_back(row);
        }

        vector<pair<int, int>> choises;

        for (int i = 0; i < this->size; ++i)
        {
            for (int j = 0; j < this->size; ++j)
            {
                if (rows[i][j] == '0')
                {
                    choises.push_back({ i, j });
                }
            }
        }

        if (choises.size() > 0)
        {
            int randind = rand() % choises.size();
            pair<int, int> choise = choises[randind];
            cout << pairToStr(choise) << std::endl;
        }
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
        string board = command[2];
        this->turn = stoi(command[3]);

        if (command[0] == "START")
        {
            if (this->colour == 'R')
                makeMove(board);
        }
        else if (command[0] == "CHANGE")
        {
            makeMove(board);
        }
        else if (command[0] == "SWAP")
        {
            opp(this->colour);
            makeMove(board);
        }
        else
            return false;

        return true;
    }

public:
    HAgent()
    {
        this->colour = 'R';
        this->turn = 0;
        this->size = 11;
    }

    HAgent(char colour, int size)
    {
        this->colour = colour;
        this->turn = 0;
        this->size = size;
    }

    void opp(char& col)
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

int main(int argc, char* argv[])
{
    string instrcolour = argv[1];
    char incolour = instrcolour[0];
    string instrsize = argv[2];
    int insize = stoi(instrsize);
    HAgent agent(incolour, insize);
    agent.run();
    return 1;
}