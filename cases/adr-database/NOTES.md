# adr-database

設計資料(ADR)の形の見本。資料の種類が論文でなくても、同じ中間表現で書けることを確かめる。
Context(前提)、Decision(結論)、Consequences、Alternatives(反対する側の主張と反論)を、主張と支えと反論に起こした。

- 根拠のない主張:`migration-2w`(Consequences に書かれているが、根拠がない)。
- 応答のない反論:`obj-scale`(書き込みの伸びについての反論に、資料は答えていない)。`obj-cost` には `rep-cost` が反論の前提を攻めて答えている。
- どこにも使われない主張:`ctx-flexible`(資料の支えでは使われていない)と `migration-2w`。結論に関わらないので、要らない前提には出ない(計画4)。
- すべての経路が通る主張:`rdb-fits`(資料の結論への経路は `why-rdb` → `why-pg` だけ)。
- 提案を使う別の経路:AI が提案した `jsonb`(`ctx-consistency`、`ctx-flexible` → `decision`)。
- `speaker` は話し手の名前で、検査には使わない。
