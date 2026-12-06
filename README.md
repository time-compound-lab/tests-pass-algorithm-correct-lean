# 『アルゴリズムは、テストが通れば正しいのか』のコード

二分探索からダイクストラ法まで　Lean で証明するプログラムの正しさ

Time & Compound Lab の本『アルゴリズムは、テストが通れば正しいのか』（コール・デュケイド）に載っているコードの全部です。

## 手に入れ方

- 緑の「Code」ボタン →「Download ZIP」で、まとめて手に入ります。
- git を使うなら：`git clone https://github.com/time-compound-lab/tests-pass-algorithm-correct-lean.git`

## 動かし方

必要なもの：Lean 4（elan で入れる。版は lean-toolchain のとおり 4.34.1）と Mathlib v4.34.1（下の lake exe cache get で取ってくる）。付録B に入れ方があります

例：

```
lake exe cache get
lake build
```

## フォルダ

`Algo/Ch01.lean` は第1章、`Algo/Ch13.lean` は第13章のように、本の章ごとに 1 つのファイルです（`Ch00.lean` は「はじめに」）。本に載せたコードを、本と同じ順に並べてあります。`lake build` が通れば、全章のコードが Lean に受け入れられたということです。`#eval` の結果も、本と同じものが表示されます。1 章だけなら `lake build Algo.Ch05` のように打ちます。本の中で、わざとエラーや警告を見せたコードは入れていません。

## 使ってよい範囲

MIT ライセンスです。自由に写し、直し、使ってください。
