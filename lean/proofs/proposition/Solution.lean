-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.DiagonalStripDefects.HardinA203981Strip

open D5.S3.StatisticalMechanics.Potts.DiagonalStripDefects

/-- Compare the literal filters by membership so their decision procedures can differ. -/
private theorem hardin203981_count_eq (n : ℕ) :
    Hardin203981.a n = HardinA203981Strip.a n := by
  unfold Hardin203981.a HardinA203981Strip.a
  apply congrArg Finset.card
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;> rfl

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro t
  simpa only [hardin203981_count_eq] using HardinA203981Strip.result t
