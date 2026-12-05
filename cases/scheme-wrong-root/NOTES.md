# scheme-wrong-root

射 `derive` の出力の役割 `contradiction` を `notA` に対応させたのに、像の木の根が `bot` である。
誤り `Arrow 'derive' of match 'm1' ends at 'bot', expected 'notA'` を返し、`valid` は `false`。
役割 `negation` と射 `conclude` は対応させていないので、欠けている部分として返す。
