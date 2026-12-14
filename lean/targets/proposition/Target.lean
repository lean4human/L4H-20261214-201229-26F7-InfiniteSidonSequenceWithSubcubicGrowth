import Mathlib

-- The natural-number index 0 stands for the first term of the sequence.
def ErdosSidonDistinctSums (a : ℕ → ℕ) : Prop :=
  0 < a 0 ∧ StrictMono a ∧
    (∀ i j k l : ℕ, i < j → k < l →
      a i + a j = a k + a l → i = k ∧ j = l) ∧
    (∀ i j k : ℕ, i < j → a i + a j ≠ a k)

def wishpool_target_prop : Prop :=
  ∃ a : ℕ → ℕ, ErdosSidonDistinctSums a ∧
    ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ k : ℕ, K < k →
      (a (k - 1) : ℝ) < η * (k : ℝ) ^ (3 : ℕ)
