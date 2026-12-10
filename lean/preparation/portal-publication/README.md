# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kurkov’s OEIS A329369 Conjecture 4 on strict excedance counts

## Original statement

    Let $a(n)$ be OEIS A329369, the strict-excedance count defined below. Let $\operatorname{wt}(k)$ be the number of ones in the binary expansion of $k$ (OEIS A000120), and let $T(k,i)$ be the rational array OEIS A358612. Does the following identity hold for every pair of integers $m,k\ge 0$?
    
    $$
    a\bigl(2^m(2k+1)\bigr)=
    \sum_{i=1}^{\operatorname{wt}(k)+2}
    i!\,i^m\,T(k,i)\,(-1)^{\operatorname{wt}(k)-i}.
    $$

## Source or original work

    Mikhail Kurkov, OEIS A329369, revision 239, FORMULA, Conjecture 4 in the 23 January 2023 contribution, line 32. Lines 5–7 define the permutation count. The scalar array is specified in OEIS A358612, revision 52.

## Definitions and assumptions

    For each integer $n\ge 0$ and every integer $M\ge 1$ with $n<2^{M-1}$, interpret $a(n)$ as the number of permutations $\pi$ of $\{1,\ldots,M\}$ whose strict excedance set is exactly
    $$
    \{j: \pi(j)>j\}
    =
    \{M-r:1\le r<M,\ \lfloor n/2^{r-1}\rfloor\bmod 2=1\}.
    $$
    This interpretation uses the binary expansion padded with leading zeros. The identity is required at every admissible size $M$ for $n=2^m(2k+1)$.
    
    The array $T(n,i)$ has nonnegative integer row indices and positive integer column indices. Its initial values are $T(n,1)=1$ for every $n\ge 0$, $T(0,2)=1$, and $T(0,i)=0$ for $i\ge 3$. For $i\ge 2$ its scalar recurrences are
    $$
    T(2h+1,i)=i\,T(h,i)+T(h,i-1)\qquad(h\ge 0),
    $$
    $$
    T(2h,i)=i\,T(h,i)+T(h,i-1)-\frac{T(2h,i-1)+T(h,i-1)}{i-1}\qquad(h\ge 1).
    $$
    The equality and the array arithmetic are over $\mathbb{Q}$. The sum includes both endpoints, and $\operatorname{wt}(k)-i$ is an integer exponent. In particular, $\operatorname{wt}(0)=0$.
