#!/bin/bash

SCRIPT_DIR=$( cd -- "$( dirname -- "${BASH_SOURCE[0]}" )" &> /dev/null && pwd )
GENDIR=$SCRIPT_DIR/../../smt-formula-simplification-generalization
GEN=$GENDIR/generalize_smtlib.py

TIMEOUT=$1

STRENGTH=""

timeout $TIMEOUT python3 $GEN - 2> /dev/null

