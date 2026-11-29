#!/usr/bin/env bash
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here/../formal-conjectures"
export PATH="$HOME/.elan/bin:$PATH"
lake env bash -c 'export LEAN_PATH="$PWD/../astra-green14-adjacent/lib:$LEAN_PATH"; exec lean "$1"' bash "$here/$1"
