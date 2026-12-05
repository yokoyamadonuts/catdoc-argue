# causal-missing-alternatives

相関と仕組みだけで因果を言う資料を、因果の主張の型(`causal`)に照らし合わせる。
ほかの説明(家庭の環境など、共通の原因)を除く主張がないので、役割 `alternativesExcluded` を対応させられず、
その役割を入力に持つ射 `infer` も対応させない(対応させると、入力の役割を対応させていない誤りになる)。
誤りはなく、欠けている部分として役割 `alternativesExcluded` と射 `infer` を返す。
