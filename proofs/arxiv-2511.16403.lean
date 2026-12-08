import OMAStatements.S_arxiv_2511_16403

open OMA.S_arxiv_2511_16403

namespace OMA.P_arxiv_2511_16403

def zeroSumSubgroup (p q : ℕ) [NeZero p] : AddSubgroup (ZMod p → ZMod q) where
  carrier := {f | ∑ i : ZMod p, f i = 0}
  add_mem' {f g} hf hg := by
    change ∑ i : ZMod p, (f i + g i) = 0
    rw [Finset.sum_add_distrib, hf, hg, add_zero]
  zero_mem' := by
    change ∑ i : ZMod p, (0 : ZMod q) = 0
    exact Finset.sum_const_zero
  neg_mem' {f} hf := by
    change ∑ i : ZMod p, -f i = 0
    rw [Finset.sum_neg_distrib, hf, neg_zero]

def shiftAddEquiv (p q : ℕ) [NeZero p] (a : ZMod p) :
    zeroSumSubgroup p q ≃+ zeroSumSubgroup p q where
  toFun f := ⟨fun i => f.1 (i + a), by
    change ∑ i : ZMod p, f.1 (Equiv.addRight a i) = 0
    rw [Equiv.sum_comp (Equiv.addRight a)]
    exact f.2⟩
  invFun f := ⟨fun i => f.1 (i + (-a)), by
    change ∑ i : ZMod p, f.1 (Equiv.addRight (-a) i) = 0
    rw [Equiv.sum_comp (Equiv.addRight (-a))]
    exact f.2⟩
  left_inv f := by
    ext i
    simp [add_assoc]
  right_inv f := by
    ext i
    simp [add_assoc]
  map_add' f g := by
    ext i
    rfl

def shiftAction (p q : ℕ) [NeZero p] :
    Multiplicative (ZMod p) →* MulAut (Multiplicative (zeroSumSubgroup p q)) where
  toFun a :=
    { toFun := fun x => Multiplicative.ofAdd (shiftAddEquiv p q (Multiplicative.toAdd a) (Multiplicative.toAdd x))
      invFun := fun x => Multiplicative.ofAdd ((shiftAddEquiv p q (Multiplicative.toAdd a)).symm (Multiplicative.toAdd x))
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      map_mul' := fun x y => by
        change Multiplicative.ofAdd (shiftAddEquiv p q _ (Multiplicative.toAdd x + Multiplicative.toAdd y)) = _
        rw [map_add]
        rfl }
  map_one' := by
    ext x i
    change (Multiplicative.toAdd x).1 (i + 0) = (Multiplicative.toAdd x).1 i
    rw [add_zero]
  map_mul' a b := by
    ext x i
    simp [MulAut.mul_apply, shiftAddEquiv]
    congr 1
    ring

lemma shift_fixed_point_free {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    [NeZero p] (a : Multiplicative (ZMod p)) (ha : a ≠ 1)
    (x : Multiplicative (zeroSumSubgroup p q))
    (hx : shiftAction p q a x = x) : x = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  set k : ZMod p := Multiplicative.toAdd a
  have hk : k ≠ 0 := by
    intro h0
    apply ha
    exact Multiplicative.toAdd.injective (by simpa [k] using h0)
  set f : zeroSumSubgroup p q := Multiplicative.toAdd x
  have hshift : ∀ i : ZMod p, f.1 (i + k) = f.1 i := by
    intro i
    have h1 := congrArg (fun y => (Multiplicative.toAdd y).1 i) hx
    exact h1
  have hstep : ∀ n : ℕ, f.1 ((n : ZMod p) * k) = f.1 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hshift, ih]
  have hconst : ∀ i : ZMod p, f.1 i = f.1 0 := by
    intro i
    have h1 := hstep (i * k⁻¹).val
    rw [ZMod.natCast_zmod_val, inv_mul_cancel_right₀ hk] at h1
    exact h1
  have hsum : (p : ZMod q) * f.1 0 = 0 := by
    have hf0 : ∑ i : ZMod p, f.1 i = 0 := f.2
    simp_rw [hconst] at hf0
    simpa [ZMod.card] using hf0
  have hp_ne : (p : ZMod q) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h0).symm
  have hf_zero : f.1 0 = 0 := (mul_eq_zero.mp hsum).resolve_left hp_ne
  apply Multiplicative.toAdd.injective
  ext i
  rw [hconst i, hf_zero]
  rfl

lemma exists_ne_one_zeroSum {p q : ℕ} (hp : p.Prime) (hq : q.Prime) [NeZero p] :
    ∃ x : Multiplicative (zeroSumSubgroup p q), x ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  let g : ZMod p → ZMod q := fun i => if i = 0 then 1 else if i = 1 then -1 else 0
  have hg : ∑ i : ZMod p, g i = 0 := by
    have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
    have hsum : ∑ i : ZMod p, g i = g 0 + g 1 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({0, 1} : Finset (ZMod p)))]
      · rw [Finset.sum_pair h01]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [g, hi.1, hi.2]
    rw [hsum]
    simp [g, h01.symm]
  refine ⟨Multiplicative.ofAdd ⟨g, hg⟩, ?_⟩
  intro h1
  have h0 := congrArg (fun y => (Multiplicative.toAdd y).1 0) h1
  simp [g] at h0

end OMA.P_arxiv_2511_16403

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_16403.main := by
  intro p q hp hq hpq
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  refine ⟨Multiplicative (OMA.P_arxiv_2511_16403.zeroSumSubgroup p q), inferInstance,
    inferInstance, OMA.P_arxiv_2511_16403.shiftAction p q, ?_, ?_⟩
  · intro x
    apply Multiplicative.toAdd.injective
    ext i
    change q • (Multiplicative.toAdd x).1 i = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · refine ⟨?_, ?_, ?_⟩
    · intro hbot
      have hmem : SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod p)) ∈
          (SemidirectProduct.inr :
            Multiplicative (ZMod p) →*
              Multiplicative (OMA.P_arxiv_2511_16403.zeroSumSubgroup p q) ⋊[OMA.P_arxiv_2511_16403.shiftAction p q]
                Multiplicative (ZMod p)).range := ⟨Multiplicative.ofAdd (1 : ZMod p), rfl⟩
      rw [hbot, Subgroup.mem_bot] at hmem
      have hright := congrArg SemidirectProduct.right hmem
      simp only [SemidirectProduct.right_inr, SemidirectProduct.one_right] at hright
      have h10 := congrArg Multiplicative.toAdd hright
      exact one_ne_zero h10
    · intro htop
      obtain ⟨x, hx⟩ := OMA.P_arxiv_2511_16403.exists_ne_one_zeroSum hp hq
      have hmem : SemidirectProduct.inl x ∈
          (SemidirectProduct.inr :
            Multiplicative (ZMod p) →*
              Multiplicative (OMA.P_arxiv_2511_16403.zeroSumSubgroup p q) ⋊[OMA.P_arxiv_2511_16403.shiftAction p q]
                Multiplicative (ZMod p)).range := by
        rw [htop]
        trivial
      rcases hmem with ⟨a, ha⟩
      have hleft := congrArg SemidirectProduct.left ha
      simp only [SemidirectProduct.left_inr, SemidirectProduct.left_inl] at hleft
      exact hx hleft.symm
    · intro g hg h hh hconj
      rcases hh with ⟨a, rfl⟩
      rcases hconj with ⟨c, hc⟩
      have hgl : g.left ≠ 1 := by
        intro hl
        apply hg
        refine ⟨g.right, ?_⟩
        ext
        · simp [hl]
        · simp
      have hleft := congrArg SemidirectProduct.left hc
      simp only [SemidirectProduct.left_inr, SemidirectProduct.mul_left,
        SemidirectProduct.inv_left, SemidirectProduct.right_inr,
        SemidirectProduct.mul_right] at hleft
      have hmul : g.left * OMA.P_arxiv_2511_16403.shiftAction p q (g.right * a)
          (OMA.P_arxiv_2511_16403.shiftAction p q g.right⁻¹ g.left⁻¹) = 1 := by
        simpa [map_one, mul_one] using hleft.symm
      have hact : OMA.P_arxiv_2511_16403.shiftAction p q a g.left = g.left := by
        have h1 : OMA.P_arxiv_2511_16403.shiftAction p q (g.right * a)
            (OMA.P_arxiv_2511_16403.shiftAction p q g.right⁻¹ g.left⁻¹) =
            (OMA.P_arxiv_2511_16403.shiftAction p q a g.left)⁻¹ := by
          rw [← MulEquiv.trans_apply, ← MulAut.mul_def, ← map_mul]
          have hcomm : g.right * a * g.right⁻¹ = a := by
            rw [mul_comm g.right a, mul_inv_cancel_right]
          rw [hcomm, map_inv]
        rw [h1] at hmul
        exact (mul_inv_eq_one.mp hmul).symm
      by_contra ha1
      have ha_ne : a ≠ 1 := by
        intro h1
        apply ha1
        rw [h1, map_one]
      exact hgl (OMA.P_arxiv_2511_16403.shift_fixed_point_free hp hq hpq a ha_ne g.left hact)
