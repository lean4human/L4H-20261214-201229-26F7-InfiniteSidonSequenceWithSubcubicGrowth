import Target
import SidonBlocks

open SidonBlocks

private theorem sidon {q : ℕ → ℕ} {g : ∀ i, ZMod (q i)} {w : Index → Word q g} (hp : ∀ i, (q i).Prime) (hi : Function.Injective q)
    (hq : ∀ i, 2^(8*(2*i+1)) < q i) (hw : ∀ p, (w p).p = p.val ∧ (w p).k = size p.val) :
    ErdosSidonDistinctSums (seq w) := by
  have hinf : (Set.ofPred (codes w)).Infinite := Set.infinite_range_of_injective (injective hp hi hq hw)
  have m := Nat.nth_strictMono hinf
  have mem := Nat.nth_mem_of_infinite hinf
  unfold ErdosSidonDistinctSums seq
  refine ⟨by omega,?_,?_,?_⟩
  · intro i j hij
    have := m hij
    dsimp
    omega
  · intro i j k l hij hkl he
    have e := unique hp hi hq hw (mem i) (mem j) (mem k) (mem l) (by omega)
    rcases e with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact ⟨m.injective h₁,m.injective h₂⟩
    · have := m hij
      have := m hkl
      omega
  · intro i j k _
    omega

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨q,hq,hi,hl,ht⟩ := bases
  obtain ⟨g,w,hw⟩ := family hq ht
  exact ⟨seq w, sidon hq hi.injective hl hw,
    growth ht (SidonBlocks.injective hq hi.injective hl hw) hw⟩
