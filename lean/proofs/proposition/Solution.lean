-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.Permutation.KurkovA329369ConjectureFour

/-! Reuses the Trureturing proof at revision 5f1bb01d92f79c036c93b564d2a7931573620ef4. -/

open D5.S1.Digit.DyadicRowPolynomialRecurrence (wt)
open D5.S1.Recurrence.Parity.DyadicExtendedStirlingBlock (T)
open D5.S3.Combinatorics.Permutation.KurkovA329369ConjectureFour (paddedCount conjecture4)

private theorem kurkovA329369Count_eq_paddedCount (w n : ℕ) :
    kurkovA329369Count w n = paddedCount w n := rfl

private theorem kurkovA329369Weight_eq_wt (n : ℕ) : kurkovA329369Weight n = wt n := rfl

private theorem kurkovA329369Array_eq_T (n : ℕ) :
    ∀ i : ℕ, kurkovA329369Array n i = T n i := by
  induction n using Nat.strong_induction_on with
  | h n rowIH =>
    intro i
    induction i with
    | zero => rw [kurkovA329369Array, T] <;> simp
    | succ i columnIH =>
      change kurkovA329369Array n (i + 1) = T n (i + 1)
      by_cases hi : i = 0
      · subst i
        rw [kurkovA329369Array, T] <;> norm_num
      · by_cases hn : n = 0
        · subst n
          rw [kurkovA329369Array, T] <;> simp
        · have hzero : i + 1 ≠ 0 := by omega
          have hone : i + 1 ≠ 1 := by omega
          have hhalf : n / 2 < n := by omega
          rw [kurkovA329369Array, T]
          simp only [hzero, hone, hn, ite_false, Nat.add_sub_cancel]
          rw [rowIH (n / 2) hhalf (i + 1), rowIH (n / 2) hhalf i, columnIH]

theorem wishpool_solution : wishpool_target_prop := by
  intro m k w hw
  simpa only [kurkovA329369Count_eq_paddedCount, kurkovA329369Weight_eq_wt,
    kurkovA329369Array_eq_T] using conjecture4 m k w hw
