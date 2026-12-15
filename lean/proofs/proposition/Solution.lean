-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.DiagonalStripDefects.HardinA203981Strip

open D5.S3.StatisticalMechanics.Potts.DiagonalStripDefects
open D5.S3.StatisticalMechanics.Potts.DiagonalStripDefects.HardinA203981StripData
open D5.S3.StatisticalMechanics.Potts.StripDefects
open D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer
open D5.S3.Combinatorics.TraceAvoidingArrays

private theorem hardin203981_bonds_eq :
    Hardin203981.betweenRowBonds 6 = HardinA229637RowColumn.betw 6 := by
  rw [between_six] <;> decide +kernel

private theorem hardin203981_defects_eq {q k : ℕ}
    (H V : Finset (Fin k × Fin k)) (rows : List (Hardin203981.Row q k)) :
    Hardin203981.defects H V rows = DefectTransfer.defects H V rows := by
  first
  | rfl
  | have bond_eq (E : Finset (Fin k × Fin k)) (r t : Hardin203981.Row q k) :
        Hardin203981.bondDefects E r t = DefectTransfer.bondDefects E r t := by
      unfold Hardin203981.bondDefects DefectTransfer.bondDefects
      apply congrArg Finset.card
      apply Finset.ext
      intro e
      simp only [Finset.mem_filter, Fin.ext_iff, eq_comm]
    have tail_eq (r : Hardin203981.Row q k) (ts : List (Hardin203981.Row q k)) :
        Hardin203981.tailDefects H V r ts = DefectTransfer.tailDefects H V r ts := by
      induction ts generalizing r with
      | nil => simp only [Hardin203981.tailDefects, DefectTransfer.tailDefects]
      | cons t ts ih =>
          simp only [Hardin203981.tailDefects, DefectTransfer.tailDefects, bond_eq, ih] <;>
            omega
    cases rows <;>
      simp only [Hardin203981.defects, DefectTransfer.defects, bond_eq, tail_eq] <;>
      omega

/-- Compare the literal filters by membership. -/
private theorem hardin203981_count_eq (n : ℕ) :
    Hardin203981.a n = HardinA203981Strip.a n := by
  unfold Hardin203981.a HardinA203981Strip.a
  apply congrArg Finset.card
  apply Finset.ext
  intro f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  apply and_congr
  · rw [hardin203981_bonds_eq, hardin203981_defects_eq]
  · unfold Hardin203981.Canonical HardinA233177Canonical.Canonical
    constructor <;> intro h i b hb <;> exact h i b hb

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro t
  simpa only [hardin203981_count_eq] using HardinA203981Strip.result t
