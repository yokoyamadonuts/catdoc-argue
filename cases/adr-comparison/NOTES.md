# adr-comparison

評価の基準を書いていない ADR を、比較による選択の型(`comparison`)に照らし合わせる。
役割 `options`、`evaluation`、`decision` と射 `decide` だけを対応させる。射 `evaluate` は入力の `criteria` に
当たる主張がないので対応させない。誤りはなく、欠けている部分として役割 `criteria` と射 `evaluate` を返す。
