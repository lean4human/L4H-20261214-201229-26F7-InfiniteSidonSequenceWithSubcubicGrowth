import Mathlib

/- The construction follows Cilleruelo, Infinite Sidon Sequences,
arXiv:1209.0326v2, Sections 2.1 to 2.3. The exponent 3/8 suffices here.
Digit sums recover the two word lengths. The common digits encode a product
of primes, and the extra digits encode the longer word's prime alone. -/

namespace SidonBlocks

theorem collision {p q r s M N u v : ℕ}
    (pp : p.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : p < 2^(3*u)) (hr : r < 2^(3*u)) (hq : q < 2^(3*v)) (hs : s < 2^(3*v))
    (hm : 2^(8*v) ≤ M) (hn : 2^(8*u-8*v) ≤ N)
    (h1 : p*q ≡ r*s [MOD M]) (h2 : p ≡ r [MOD N]) :
    p=r ∨ p=s := by
  by_cases h : 3*u ≤ 8*u-8*v
  · have ht := (Nat.pow_le_pow_right (by decide : (2:ℕ)>0) h).trans hn
    exact .inl (h2.eq_of_lt_of_lt (hp.trans_le ht) (hr.trans_le ht))
  have he : 3*u+3*v ≤ 8*v := by omega
  have ht := (Nat.pow_le_pow_right (by decide : (2:ℕ)>0) he).trans hm
  rw [pow_add] at ht
  have eq := h1.eq_of_lt_of_lt
    ((Nat.mul_lt_mul_of_lt_of_lt hp hq).trans_le ht)
    ((Nat.mul_lt_mul_of_lt_of_lt hr hs).trans_le ht)
  have d : p ∣ r*s := eq ▸ dvd_mul_right p q
  exact (pp.dvd_mul.mp d).imp (Nat.prime_dvd_prime_iff_eq pp pr).mp
    (Nat.prime_dvd_prime_iff_eq pp ps).mp

theorem digit_exists (q : ℕ) (hq : q.Prime) :
    ∃ g : ZMod q, ∀ p : ℕ, ¬q ∣ p → ∃ d : ℕ, q ≤ d ∧ d < 2*q ∧ g^d = (p : ZMod q) := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α:=(ZMod q)ˣ)
  refine ⟨g,?_⟩
  intro p hp
  have hn : (p : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff p q).mp hp
  let u : (ZMod q)ˣ := Units.mk0 p hn
  obtain ⟨n,he⟩ := (Submonoid.mem_powers_iff _ _).mp (hg (u / g^q))
  let d := n % orderOf g
  have hd : d < q := by
    have le : orderOf g ≤ Nat.card (ZMod q)ˣ := orderOf_le_card
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card] at le
    exact (Nat.mod_lt n (orderOf_pos g)).trans_le (le.trans (Nat.sub_le _ _))
  refine ⟨d+q,by omega,by omega,?_⟩
  have ht : g^(d+q) = u := by rw [pow_add,pow_mod_orderOf,he,div_mul_cancel]
  exact congrArg Units.val ht

def weight (q : ℕ → ℕ) (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, (4*q i)

def encode (q d : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, weight q i * d i

theorem encode_lt {q d : ℕ → ℕ} {n : ℕ} (hb : ∀ i < n, d i < 4*q i) :
    encode q d n < weight q n := by
  induction n with
  | zero => simp [encode,weight]
  | succ n ih =>
    have h := ih (fun i hi => hb i (by omega))
    have h' := Nat.mul_le_mul_left (weight q n) (show d n + 1 ≤ 4*q n from hb n (by omega))
    rw [Nat.mul_add,Nat.mul_one] at h'
    have he : encode q d (n+1) = encode q d n + weight q n * d n :=
      Finset.sum_range_succ _ _
    have hw : weight q (n+1) = weight q n * (4*q n) := Finset.prod_range_succ _ _
    rw [he,hw,add_comm]
    exact lt_of_lt_of_le (Nat.add_lt_add_left h _) h'

theorem digit_eq {q d e : ℕ → ℕ} {n : ℕ} (hd : ∀ i < n, d i < 4*q i)
    (he : ∀ i < n, e i < 4*q i) (h : encode q d n = encode q e n) :
    ∀ i < n, d i = e i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have dl := fun i (hi : i < n) => hd i (by omega)
    have el := fun i (hi : i < n) => he i (by omega)
    have h₁ := encode_lt dl
    have h₂ := encode_lt el
    have ha : encode q d n + weight q n * d n = encode q e n + weight q n * e n := by
      simpa only [encode,Finset.sum_range_succ] using h
    have hb := congrArg (fun z => z % weight q n) ha
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂] at hb
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · exact ih dl el hb i hi
    · rw [hb] at ha
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < weight q i) (Nat.add_left_cancel ha)

theorem encode_add (q d e : ℕ → ℕ) (n : ℕ) :
    encode q (fun i => d i + e i) n = encode q d n + encode q e n := by
  simp [encode,mul_add,Finset.sum_add_distrib]

def Valid (q d : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ i, d i < 2*q i ∧ (i < k → q i ≤ d i) ∧ (k ≤ i → d i = 0)

theorem lengths {q d e f g : ℕ → ℕ} {u v w z : ℕ}
    (hd : Valid q d u) (he : Valid q e v) (hf : Valid q f w) (hg : Valid q g z)
    (hu : v ≤ u) (hw : z ≤ w) (hs : ∀ i, d i + e i = f i + g i) :
    u = w ∧ v = z := by
  have long (i : ℕ) : i < u ↔ i < w := by
    have := hd i
    have := he i
    have := hf i
    have := hg i
    have := hs i
    omega
  have short (i : ℕ) : i < v ↔ i < z := by
    have := hd i
    have := he i
    have := hf i
    have := hg i
    have := hs i
    omega
  have := long u
  have := long w
  have := short v
  have := short z
  omega

theorem pad {q d : ℕ → ℕ} {k n : ℕ} (hd : Valid q d k) (h : k ≤ n) :
    encode q d n = encode q d k := by
  unfold encode
  symm
  refine Finset.sum_subset (Finset.range_mono h) ?_
  intro i _ hi
  rw [(hd i).2.2 (not_lt.mp (mt Finset.mem_range.mpr hi)),mul_zero]

theorem digits {q d e f g : ℕ → ℕ} {u v w z : ℕ}
    (hd : Valid q d u) (he : Valid q e v) (hf : Valid q f w) (hg : Valid q g z)
    (hs : encode q d u + encode q e v = encode q f w + encode q g z) :
    ∀ i, d i + e i = f i + g i := by
  intro i
  let n := u+v+w+z+i+1
  have h : encode q (fun j => d j + e j) n = encode q (fun j => f j + g j) n := by
    rw [encode_add,encode_add,pad hd (n:=n) (by unfold n; omega),
      pad he (n:=n) (by unfold n; omega),pad hf (n:=n) (by unfold n; omega),
      pad hg (n:=n) (by unfold n; omega)]
    exact hs
  refine digit_eq ?_ ?_ h i (by unfold n; omega)
  · intro j _
    have := (hd j).1
    have := (he j).1
    omega
  · intro j _
    have := (hf j).1
    have := (hg j).1
    omega

theorem collect {q : ℕ → ℕ} (hp : ∀ i, (q i).Prime) (hi : Function.Injective q)
    {a b : ℕ} (s : Finset ℕ) (h : ∀ i ∈ s, a ≡ b [MOD q i]) :
    a ≡ b [MOD ∏ i ∈ s, q i] := by
  have aux (x y : ℕ) (hle : x ≤ y) (hh : ∀ i ∈ s, x ≡ y [MOD q i]) :
      x ≡ y [MOD ∏ i ∈ s, q i] := by
    apply (Nat.modEq_iff_dvd' hle).mpr
    rw [← Finset.prod_image (f:=fun n : ℕ => n) (hi.injOn (s:=s))]
    apply Finset.prod_primes_dvd
    · intro p hmem
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hmem
      exact Nat.prime_iff.mp (hp i)
    · intro p hmem
      obtain ⟨i,his,rfl⟩ := Finset.mem_image.mp hmem
      exact (Nat.modEq_iff_dvd' hle).mp (hh i his)
  rcases le_total a b with hle|hle
  · exact aux a b hle h
  exact (aux b a hle (fun i his => (h i his).symm)).symm

structure Word (q : ℕ → ℕ) (g : ∀ i, ZMod (q i)) where
  p : ℕ
  k : ℕ
  d : ℕ → ℕ
  prime : p.Prime
  bound : p < 2^(3*k^2)
  valid : Valid q d k
  log : ∀ i < k, (g i)^(d i) = (p : ZMod (q i))

variable {q : ℕ → ℕ} {g : ∀ i, ZMod (q i)}

def Word.val (a : Word q g) := encode q a.d a.k

-- The product of the moduli on [a,b) is at least 2^(8b²-8a²).
theorem partial_product (hq : ∀ i, 2^(8*(2*i+1)) < q i) {a b : ℕ} (h : a ≤ b) :
    2^(8*b^2-8*a^2) ≤ ∏ i ∈ Finset.Ico a b, q i := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Finset.prod_Ico_succ_top hb]
    refine le_trans ?_ (Nat.mul_le_mul ih (hq b).le)
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have hh : 8*a^2 ≤ 8*b^2 := by gcongr
    rw [show 8*(b+1)^2 = 8*b^2 + 8*(2*b+1) by ring]
    omega

theorem shared (hp : ∀ i, (q i).Prime) (hi : Function.Injective q)
    (hq : ∀ i, 2^(8*(2*i+1)) < q i)
    (a b c d : Word q g) (hba : b.k ≤ a.k) (hdc : d.k ≤ c.k)
    (h : a.val + b.val = c.val + d.val) : a.p = c.p ∨ a.p = d.p := by
  have hd := digits a.valid b.valid c.valid d.valid h
  obtain ⟨h₁,h₂⟩ := lengths a.valid b.valid c.valid d.valid hba hdc hd
  have hprod : a.p*b.p ≡ c.p*d.p [MOD ∏ i ∈ Finset.Ico 0 b.k, q i] := by
    apply collect hp hi
    intro i hmem
    obtain ⟨_,hl⟩ := Finset.mem_Ico.mp hmem
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul,Nat.cast_mul,← a.log i (by omega),← b.log i hl,
      ← c.log i (by omega),← d.log i (by omega),← pow_add,← pow_add,hd]
  have htop : a.p ≡ c.p [MOD ∏ i ∈ Finset.Ico b.k a.k, q i] := by
    apply collect hp hi
    intro i hmem
    obtain ⟨hb,ha⟩ := Finset.mem_Ico.mp hmem
    have he := hd i
    rw [(b.valid i).2.2 hb,(d.valid i).2.2 (by omega),add_zero,add_zero] at he
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [← a.log i ha,← c.log i (by omega),he]
  apply collision a.prime c.prime d.prime a.bound _ b.bound _ _ (partial_product hq hba) hprod htop
  · rw [h₁]
    exact c.bound
  · rw [h₂]
    exact d.bound
  · simpa using partial_product hq (Nat.zero_le b.k)

theorem bases : ∃ q : ℕ → ℕ, (∀ i, (q i).Prime) ∧ StrictMono q ∧
    (∀ i, 2^(8*(2*i+1)) < q i) ∧ ∀ i, q i ≤ 2^(8*(2*i+1)+1) := by
  choose q hq using fun i : ℕ => Nat.exists_prime_lt_and_le_two_mul (2^(8*(2*i+1))) (by positivity)
  have top : ∀ i, q i ≤ 2^(8*(2*i+1)+1) := by
    intro i
    rw [pow_succ,mul_comm]
    exact (hq i).2.2
  refine ⟨q,fun i => (hq i).1,?_,fun i => (hq i).2.1,top⟩
  intro i j hij
  exact (top i).trans_lt ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega :
    8*(2*i+1)+1 ≤ 8*(2*j+1))).trans_lt (hq j).2.1)

def Large (p : ℕ) := p.Prime ∧ 2^108 ≤ p

theorem size_ex (p : ℕ) : ∃ k : ℕ, p < 2^(3*k^2) :=
  ⟨p+1, Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by nlinarith))⟩

noncomputable def size (p : ℕ) := Nat.find (size_ex p)

theorem smaller {p : ℕ} (hp : Large p) (top : ∀ i, q i ≤ 2^(8*(2*i+1)+1))
    {i : ℕ} (hi : i < size p) : q i < p := by
  have h : 2^(3*i^2) ≤ p := le_of_not_gt (Nat.find_min (size_ex p) hi)
  apply (top i).trans_lt
  by_cases he : i ≤ 6
  · exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega : 8*(2*i+1)+1 < 108)) hp.2
  · exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by nlinarith : 8*(2*i+1)+1 < 3*i^2)) h

theorem family (hq : ∀ i, (q i).Prime) (top : ∀ i, q i ≤ 2^(8*(2*i+1)+1)) :
    ∃ g : ∀ i, ZMod (q i), ∃ w : {p : ℕ // Large p} → Word q g,
      ∀ p, (w p).p = p.val ∧ (w p).k = size p.val := by
  choose g hg using fun i => digit_exists _ (hq i)
  have hw : ∀ p : {p : ℕ // Large p}, ∃ w : Word q g, w.p = p.val ∧ w.k = size p.val := by
    intro p
    have h : ∀ i : ℕ, ∃ d : ℕ, d < 2*q i ∧ (i < size p.val →
        q i ≤ d ∧ g i ^ d = (p.val : ZMod (q i))) ∧ (size p.val ≤ i → d = 0) := by
      intro i
      by_cases hi : i < size p.val
      · have hc := smaller p.property top hi
        obtain ⟨d,hl,hu,he⟩ := hg i p.val (fun hd =>
          (Nat.prime_dvd_prime_iff_eq (hq i) p.property.1).mp hd |>.not_lt hc)
        exact ⟨d,hu,fun _ => ⟨hl,he⟩,fun hle => (hi.not_ge hle).elim⟩
      · have := (hq i).pos
        exact ⟨0,by omega,fun hlt => (hi hlt).elim,fun _ => rfl⟩
    choose d hd using h
    exact ⟨⟨p.val,size p.val,d,p.property.1,Nat.find_spec (size_ex p.val),
      fun i => ⟨(hd i).1,fun hi => ((hd i).2.1 hi).1,(hd i).2.2⟩,
      fun i hi => ((hd i).2.1 hi).2⟩,rfl,rfl⟩
  choose w hw using hw
  exact ⟨g,w,hw⟩

abbrev Index := {p : ℕ // Large p}

instance : Infinite Index := by
  apply (Set.infinite_coe_iff (s:={p : ℕ | Large p})).mpr
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨p,hl,hp⟩ := Nat.exists_infinite_primes (max (n+1) (2^108))
  exact ⟨p,⟨hp,le_trans (le_max_right _ _) hl⟩,le_trans (le_max_left _ _) hl⟩

def codes (w : Index → Word q g) := Set.range (fun p => (w p).val)

theorem unique {w : Index → Word q g} (hp : ∀ i, (q i).Prime) (hi : Function.Injective q)
    (hq : ∀ i, 2^(8*(2*i+1)) < q i) (hw : ∀ p, (w p).p = p.val ∧ (w p).k = size p.val)
    {x y z t : ℕ} (hx : x ∈ codes w) (hy : y ∈ codes w) (hz : z ∈ codes w) (ht : t ∈ codes w)
    (hs : x+y=z+t) : (x=z ∧ y=t) ∨ (x=t ∧ y=z) := by
  have aux (a b c d : Index) (hab : (w b).k ≤ (w a).k) (hcd : (w d).k ≤ (w c).k)
      (e : (w a).val + (w b).val = (w c).val + (w d).val) :
      (w a).val = (w c).val ∨ (w a).val = (w d).val := by
    have he := shared hp hi hq _ _ _ _ hab hcd e
    rw [(hw a).1,(hw c).1,(hw d).1] at he
    exact he.imp (fun h => congrArg (fun i => (w i).val) (Subtype.ext h))
      (fun h => congrArg (fun i => (w i).val) (Subtype.ext h))
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  obtain ⟨c,rfl⟩ := hz
  obtain ⟨d,rfl⟩ := ht
  dsimp only at hs ⊢
  rcases le_total (w b).k (w a).k with hab|hab <;>
    rcases le_total (w d).k (w c).k with hcd|hcd
  · have := aux a b c d hab hcd hs
    omega
  · have := aux a b d c hab hcd (by omega)
    omega
  · have := aux b a c d hab hcd (by omega)
    omega
  · have := aux b a d c hab hcd (by omega)
    omega

theorem injective {w : Index → Word q g} (hp : ∀ i, (q i).Prime) (hi : Function.Injective q)
    (hq : ∀ i, 2^(8*(2*i+1)) < q i) (hw : ∀ p, (w p).p = p.val ∧ (w p).k = size p.val) :
    Function.Injective (fun p => (w p).val) := by
  intro a b he
  have h := shared hp hi hq (w a) (w a) (w b) (w b) le_rfl le_rfl (congrArg (fun t => t+t) he)
  rw [(hw a).1,(hw b).1,or_self] at h
  exact Subtype.ext h

noncomputable def seq (w : Index → Word q g) (n : ℕ) := 2 * Nat.nth (codes w) n + 1

theorem prime_count (y : ℕ) :
    2^y ≤ (y+1) * (Nat.primeCounting (2^y) + 1) := by
  let x : ℕ := 2^y
  have h := (Chebyshev.psi_ge x).trans (Chebyshev.psi_le_primeCounting_mul_log x)
  have he : Real.log (x:ℝ) = y * Real.log 2 := by
    unfold x
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hx : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by unfold x; exact Nat.one_le_two_pow)
  have hl := Real.log_le_log (by linarith : 0 < (x:ℝ)+1)
    (by linarith : (x:ℝ)+1 ≤ 2*x)
  rw [Real.log_mul (by norm_num) (by linarith),he] at hl
  rw [he] at h
  have hn : (x:ℝ) ≤ ((y:ℝ)+1)*((Nat.primeCounting x:ℝ)+1) := by
    apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1:ℝ)<2))
    have := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Nat.primeCounting x)) (Real.log_pos (by norm_num : (1:ℝ)<2)).le
    linarith
  exact_mod_cast hn

theorem polynomial (n : ℕ) (hn : 16 ≤ n) : 12*n^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith

-- Even after removing the initial primes, enough tags fit into n digits.
theorem many (n : ℕ) (hn : 16 ≤ n) :
    2^(3*n^2-n)+2^108 ≤ Nat.primeCounting (2^(3*n^2-1)) := by
  have he := prime_count (3*n^2-1)
  have ht : 3*n^2-1+1 = 3*n^2 := by
    have : 1 ≤ 3*n^2 := by nlinarith
    omega
  rw [ht] at he
  have h1 : 2^(108+1) ≤ (2:ℕ)^(3*n^2-n) := by
    apply Nat.pow_le_pow_right (by decide)
    have : 109+n ≤ 3*n^2 := by nlinarith
    omega
  have h2 : 3*n^2 * (2 * 2^(3*n^2-n)) ≤ (2:ℕ)^(3*n^2-1) := by
    have hn' : n ≤ 3*n^2 := by nlinarith
    have h3 := Nat.mul_le_mul_right (2^(3*n^2-n)) (polynomial n hn)
    rw [← pow_add,show n+(3*n^2-n) = (3*n^2-1)+1 by omega,pow_succ 2 (3*n^2-1)] at h3
    nlinarith
  have hh := Nat.le_of_mul_le_mul_left (h2.trans he) (show 0 < 3*n^2 by positivity)
  omega

theorem weight_bound (top : ∀ i, q i ≤ 2^(8*(2*i+1)+1)) (n : ℕ) :
    weight q n ≤ 2^(8*n^2+3*n) := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    have he : weight q (n+1) = weight q n * (4*q n) := Finset.prod_range_succ _ _
    rw [he]
    apply le_trans (Nat.mul_le_mul ih (Nat.mul_le_mul_left 4 (top n)))
    rw [show (4:ℕ) = 2^2 by decide,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    exact le_of_eq (by ring)

def cap (n : ℕ) := 2^(3*n^2-n)

theorem bound {w : Index → Word q g} (top : ∀ i, q i ≤ 2^(8*(2*i+1)+1))
    (hinj : Function.Injective (fun p => (w p).val))
    (hw : ∀ p, (w p).p = p.val ∧ (w p).k = size p.val)
    (n : ℕ) (hn : 16 ≤ n) (k : ℕ) (hk : k < cap n) :
    seq w k < 2^(8*n^2+3*n+1) := by
  classical
  let P := (Finset.range (2^(3*n^2-1)+1)).filter Nat.Prime
  let S := P \ Finset.range (2^108)
  have hP : cap n + 2^108 ≤ P.card := by
    have h := many n hn
    unfold Nat.primeCounting Nat.primeCounting' at h
    rw [Nat.count_eq_card_filter_range] at h
    exact h
  have hS : cap n ≤ S.card := by
    have h := Finset.le_card_sdiff (t:=P) (s:=Finset.range (2^108))
    rw [Finset.card_range] at h
    unfold S
    omega
  have ok (p : S) : Large p.val := by
    obtain ⟨h,hh⟩ := Finset.mem_sdiff.mp p.property
    exact ⟨(Finset.mem_filter.mp h).2,not_lt.mp (mt Finset.mem_range.mpr hh)⟩
  let tag : S → Index := fun p => ⟨p.val,ok p⟩
  have ht : Function.Injective tag := fun _ _ h => Subtype.ext (congrArg (fun p : Index => p.val) h)
  let pred : ℕ → Prop := fun i => i ∈ codes w
  have hc : S.attach.card ≤ ((Finset.range (weight q n)).filter pred).card := by
    apply Finset.card_le_card_of_injOn (fun p => (w (tag p)).val) _ (hinj.comp ht).injOn
    intro p _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_,⟨tag p,rfl⟩⟩
    have hs : p.val < 2^(3*n^2) := by
      have hh := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp p.property).1).1
      apply lt_of_le_of_lt (Nat.le_of_lt_succ hh)
      apply Nat.pow_lt_pow_right (by decide)
      have : 0 < 3*n^2 := by positivity
      omega
    have hwk : (w (tag p)).k ≤ n := by
      rw [(hw _).2]
      exact Nat.find_min' (size_ex p.val) hs
    dsimp only [Word.val]
    rw [← pad (w (tag p)).valid hwk]
    exact encode_lt (fun i _ => by have := ((w (tag p)).valid i).1; omega)
  rw [Finset.card_attach] at hc
  have hval : Nat.nth (codes w) k < weight q n := by
    apply Nat.nth_lt_of_lt_count (p:=pred)
    rw [Nat.count_eq_card_filter_range]
    exact hk.trans_le (hS.trans hc)
  have := weight_bound top n
  unfold seq
  rw [pow_succ 2 (8*n^2+3*n)]
  omega

-- At the first scale covering k, the previous scale bounds k³ from below.
theorem growth {w : Index → Word q g} (top : ∀ i, q i ≤ 2^(8*(2*i+1)+1))
    (hinj : Function.Injective (fun p => (w p).val))
    (hw : ∀ p, (w p).p = p.val ∧ (w p).k = size p.val)
    (η : ℝ) (he : 0 < η) : ∃ K : ℕ, ∀ k : ℕ, K < k →
      (seq w (k-1) : ℝ) < η * (k : ℝ)^3 := by
  obtain ⟨D,hD⟩ := exists_nat_gt (1/η)
  let L := max D 24
  refine ⟨2^(3*L^2),?_⟩
  intro k hk
  have hex : ∃ n : ℕ, k ≤ cap (n+1) := by
    refine ⟨k, Nat.lt_two_pow_self.le.trans ?_⟩
    unfold cap
    apply Nat.pow_le_pow_right (by decide)
    have : k+(k+1) ≤ 3*(k+1)^2 := by nlinarith
    omega
  let n := Nat.find hex
  have hu : k ≤ cap (n+1) := Nat.find_spec hex
  have hl : L ≤ n := by
    by_contra! h
    have hs : 3*(n+1)^2 ≤ 3*L^2 := by
      gcongr
      exact h
    exact hk.not_ge (hu.trans (Nat.pow_le_pow_right (by decide) (by omega : 3*(n+1)^2-(n+1) ≤ 3*L^2)))
  have hn : 24 ≤ n := (le_max_right _ _).trans hl
  have hlo : cap n < k := by
    have h := Nat.find_min hex (show n-1 < n by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
    exact not_le.mp h
  have hb := bound top hinj hw (n+1) (by omega) (k-1) (by omega)
  have hg : seq w (k-1) * 2^n < k^3 := by
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hb (by positivity : 0 < (2:ℕ)^n))
    apply le_trans _ (Nat.pow_le_pow_left hlo.le 3)
    unfold cap
    rw [← pow_add,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have hsq : 23*n+12 ≤ n^2 := by nlinarith
    have heq : 8*(n+1)^2+3*(n+1)+1+n = 8*n^2+20*n+12 := by ring
    omega
  have ht : (1:ℝ)/η < (2:ℝ)^n := by
    have ht : D ≤ 2^n := (le_max_left _ _).trans (hl.trans Nat.lt_two_pow_self.le)
    exact hD.trans_le (by exact_mod_cast ht)
  have hpos : 1 < (2:ℝ)^n * η := (div_lt_iff₀ he).mp ht
  have hg' : (seq w (k-1):ℝ) * (2:ℝ)^n < (k:ℝ)^3 := by exact_mod_cast hg
  calc
    (seq w (k-1):ℝ) ≤ (seq w (k-1):ℝ) * ((2:ℝ)^n * η) :=
      le_mul_of_one_le_right (by positivity) hpos.le
    _ = η * ((seq w (k-1):ℝ) * (2:ℝ)^n) := by ring
    _ < _ := mul_lt_mul_of_pos_left hg' he

end SidonBlocks
