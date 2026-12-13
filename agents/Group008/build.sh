#!/bin/bash
set -e
g++ -O3 -flto -DNDEBUG -o agents/Group008/hexbot agents/Group008/*.cpp
