#!/bin/sh
set -eu
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
mkdir -p OMAStatements
cp Statement.lean OMAStatements/S_mo_279388.lean
lean -o OMAStatements/S_mo_279388.olean OMAStatements/S_mo_279388.lean
lean -o Proof.olean mo-279388.lean
lean Audit.lean