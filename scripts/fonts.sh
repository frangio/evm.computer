#!/usr/bin/env bash
# Rebuilds the fonts in public/fonts from their sources. Needs uv.
set -euo pipefail
cd "$(dirname "$0")/../public/fonts"
tmp=$(mktemp -d)
trap 'rm -r "$tmp"' EXIT
raw=https://raw.githubusercontent.com
curl -sfL "$raw/eigilnikolajsen/commit-mono/d407cd2bf8e01ca1db70544052fbbb9606406c3b/src/fonts/fontlab/CommitMonoV143-VF.ttf" -o "$tmp/commit.ttf"
curl -sfL "$raw/google/fonts/ba5b6e57f9ba58c967fbe54dafb5eaa12fcc77c9/ofl/inter/Inter%5Bopsz,wght%5D.ttf" -o "$tmp/inter.ttf"
tool() { uv run -q --with fonttools==4.60.1 --with brotli==1.1.0 "$@"; }

# Name of the output, source, position on its axes, features to keep
cut() {
  tool fonttools varLib.instancer -q "$tmp/$2.ttf" $3 -o "$tmp/$1.ttf"
  tool pyftsubset "$tmp/$1.ttf" --output-file="$1.woff2" --flavor=woff2 --no-hinting --layout-features="$4" \
    --unicodes=U+20-7E,U+A0,U+AC,U+B2-B3,U+B7,U+B9,U+D7,U+2013-2014,U+2018-201D,U+2026,U+2070-2089,U+2190-2193,U+2208-2209,U+2212,U+2227-2228,U+2260-2261,U+2264-2265,U+2715
}
# At 437, the strokes of Commit Mono are as thick as those of Inter at 400.
cut CommitMono-400 commit 'wght=437 ital=0' ss05,cv06
cut CommitMono-600 commit 'wght=700 ital=0' ss05,cv06
cut Inter-400 inter 'wght=400 opsz=14' ccmp,locl,mark,kern,calt,cv03,cv04
