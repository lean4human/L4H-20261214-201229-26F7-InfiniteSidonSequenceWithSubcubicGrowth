# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős’s subcubic growth question for infinite Sidon sequences

## Original statement

    Does there exist an infinite $B_2$ sequence in the printed sense with $a_k=o(k^3)$? Equivalently, for every real $\eta>0$ there must be a nonnegative integer $K$ such that
    $$
    a_k<\eta k^3 \qquad (k>K).
    $$

## Source or original work

    Paul Erdős, A Survey of Problems in Combinatorial Number Theory (1980), printed p. 98 (PDF p. 10). The question offering one hundred dollars and the parenthetical added in proof.

## Definitions and assumptions

    Use the definition on printed page 98. The sequence consists of positive integers with $1\le a_1<a_2<\cdots$. All sums of at most two distinct terms must be different for different choices of terms. Thus the sums $a_i+a_j$ with $i<j$ are pairwise distinct and none equals a single term. The empty sum, if included, is zero.

## Source attribution

Authors: Paul Erdős

Location: Printed p. 98 (PDF p. 10). The question offering one hundred dollars and the parenthetical added in proof.

Erdős posed the subcubic question and credits Miklós Ajtai, János Komlós and Endre Szemerédi with an affirmative answer in the printed proof note. The proof appears in their separate paper. Cilleruelo independently provides a construction whose enumeration has a smaller power exponent than three.

Previous manuscript commit: `cd14281377dce9e4caf7ef7728c42300917c6f97`

## 中文题名

Erdős 关于无限 Sidon 序列的次三次增长问题

## 中文题面

是否存在一条按原刊定义的无限 $B_2$ 序列，使得 $a_k=o(k^3)$？等价地，对每个实数 $\eta>0$，都存在非负整数 $K$，使得
$$
a_k<\eta k^3 \qquad (k>K)
$$

## 中文假设

采用印刷第 98 页的定义。数列由正整数组成，且 $1\le a_1<a_2<\cdots$。每种至多选取两个不同项的取法都须给出不同的和。因此，$i<j$ 时的 $a_i+a_j$ 两两不同，且均不等于任何单项。空和若计入，其值为零。

## 中文来源说明

Paul Erdős，《A Survey of Problems in Combinatorial Number Theory》（1980），印刷第 98 页（PDF 第 10 页）。悬赏一百美元的提问及其后校样增补。

## Mathematical value

The assertion isolates the first improvement on the cubic enumeration bound and specifies exactly what an affirmative construction has to achieve.

## 中文价值说明

固定超越三次增长上界的原问，并明确一条有效见证必须满足的极限条件。
