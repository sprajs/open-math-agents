#!/bin/bash
set -eu
d=$(cd "$(dirname "$0")" && pwd)
cd "$d/../formal-conjectures"
export PATH="$HOME/.elan/bin:$PATH"
lake env bash -c 'export LEAN_PATH="$1/lib:$LEAN_PATH"; shift; exec lean "$@"' bash "$d" "$@"
