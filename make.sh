#!/usr/bin/env sh

ID=$(git show-ref --head | grep HEAD | cut -c1-8)
DATE=$(date +'%e %B %Y')

cat > inc.tex <<EOF
\\def\\gitid{$ID}
\\def\\pubdate{$DATE}
EOF

latex paxos-reconf
latex paxos-reconf
