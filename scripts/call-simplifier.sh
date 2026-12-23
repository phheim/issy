#!/bin/bash

SCRIPT_DIR=$( cd -- "$( dirname -- "${BASH_SOURCE[0]}" )" &> /dev/null && pwd )
SIMPDIR=$SCRIPT_DIR/../../smt-formula-simplification-generalization
SIMP=$SIMPDIR/simplify_smtlib.py

TIMEOUT=$1

STRENGTH=""

case $2 in
    1)
        STRENGTH="-s redundancy" # least aggressive simplification
        ;;
    2)
        STRENGTH="-s expansion"
        ;;
    3)
        STRENGTH="-s full" # most aggressive simplification
        ;;
    4)
        STRENGTH="-s full --reintroduce-eq" # most aggressive simplification plus eq finding
        ;;
    *)
        STRENGTH="" # default simplification
        ;;   
esac

timeout $TIMEOUT python3 $SIMP - $STRENGTH --verify 2> /dev/null

