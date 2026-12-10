# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The recurrence conjecture for OEIS A203981’s six-column arrays

## Original statement

    Let $a(n)$, for each integer $n\ge 1$, count the $(n+1)\times6$ arrays defined below. Prove that, for every integer $n\ge7$,
    
    $$a(n)=25a(n-1)-45a(n-2)-963a(n-3)+2025a(n-4)+3645a(n-5)-6561a(n-6).$$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A203981 (entry dated 9 January 2012). FORMULA, first line beginning “Empirical: a(n) = 25*a(n-1)”. The array rule is in the entry name and the published offset is 1 in OFFSET.

## Definitions and assumptions

    The entries are in $\{0,1,2\}$. In every contiguous $2\times2$ block, the two entries on the main diagonal differ and the two on the antidiagonal differ. When the array is read row by row, from left to right within each row and from top to bottom, the distinct values first appear in increasing order starting at $0$. Equivalently, whenever a value $c$ occurs, every smaller nonnegative value has occurred at an earlier cell. The equality is over $\mathbb{Z}$.
