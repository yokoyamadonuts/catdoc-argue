# modal-missing-premise

支え `s1` の前提は `G` だけだが、導出は `premise` の葉に `(imp G H)` を使う。
その式は支えの前提の主張のどれとも一致しないので、書かれていない前提の候補(`missingPremises`)として返り、支えは `failed` になる。
