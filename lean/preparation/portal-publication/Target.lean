import Mathlib

abbrev Hardin203981.Row (q k : ℕ) := Fin k → Fin q

/-- Count equal pairs of entries along the specified bonds. -/
def Hardin203981.bondDefects {q k : ℕ} (E : Finset (Fin k × Fin k))
    (r t : Hardin203981.Row q k) : ℕ :=
  (E.filter fun e => r e.1 = t e.2).card

def Hardin203981.tailDefects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    Hardin203981.Row q k → List (Hardin203981.Row q k) → ℕ
  | _, [] => 0
  | r, t :: ts =>
      Hardin203981.bondDefects V r t + Hardin203981.bondDefects H t t +
        Hardin203981.tailDefects H V t ts

def Hardin203981.defects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    List (Hardin203981.Row q k) → ℕ
  | [] => 0
  | r :: rs => Hardin203981.bondDefects H r r + Hardin203981.tailDefects H V r rs

/-- Pairs of adjacent columns, oriented from the upper row to the lower row. -/
def Hardin203981.betweenRowBonds (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun e => e.2.val = e.1.val + 1 ∨ e.1.val = e.2.val + 1

/-- Each smaller colour must have appeared at an earlier cell. -/
def Hardin203981.Canonical {C : Type*} [LT C] {k : ℕ} (f : C → Fin k) : Prop :=
  ∀ i b, b < f i → ∃ j, j < i ∧ f j = b

/-- Count row-major canonical arrays with n+1 rows, six columns, and zero diagonal defects. -/
noncomputable def Hardin203981.a (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun f : Fin (n + 1) × Fin 6 → Fin 3 =>
    Hardin203981.defects ∅ (Hardin203981.betweenRowBonds 6)
        (List.ofFn fun i j => f (i, j)) = 0 ∧
    (@Hardin203981.Canonical (Fin (n + 1) × Fin 6)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 f)).card

/-- OEIS A203981's recurrence at every published index with six predecessors. -/
def wishpool_target_prop : Prop :=
  ∀ t : ℕ,
    (Hardin203981.a (t + 7) : ℤ) =
      25 * (Hardin203981.a (t + 6) : ℤ) - 45 * (Hardin203981.a (t + 5) : ℤ) -
        963 * (Hardin203981.a (t + 4) : ℤ) + 2025 * (Hardin203981.a (t + 3) : ℤ) +
        3645 * (Hardin203981.a (t + 2) : ℤ) - 6561 * (Hardin203981.a (t + 1) : ℤ)
