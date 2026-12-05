# reductio-implicit-assumption

帰謬法の型に、仮定を明示しない対応を照らし合わせる(設計資料の「できたことの確かめ方」の目標2)。
`cases/reductio` と同じ論証に、役割 `contradiction`、`negation` と射 `conclude` だけを対応させる。
`conclude` が解消する役割 `assumption` は対応させていないので、解消は検査しない。
誤りはなく(`valid: true`)、欠けている部分として役割 `assumption` と射 `derive` を返す。
