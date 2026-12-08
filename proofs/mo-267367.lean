import OMAStatements.S_mo_267367

/-!
Proof for mo-267367. The example follows David Handelman's comment on the question, with the
finite matrices in place of all finite rank endomorphisms.

Let `V` be the vector space over `ZMod 2` with basis `e 0, e 1, ...`, and let `R` be the ring of
endomorphisms `f` of `V` such that `f` or `f - 1` is a finite matrix: it kills `e k` for all
large `k` and maps into the span of finitely many `e i`.

* `R` is prime: if `a` and `b` are nonzero, pick `i` with `a (e i) ≠ 0` and `v`, `m` with
  `(b v) m ≠ 0`; the matrix unit `r` sending `e m` to `e i` gives `(a * r * b) v = a (e i) ≠ 0`.
* For each `i` the elements of `R` with image in the line of `e i` form a minimal right ideal.
* The finite matrices form a right ideal `A`. It is a sum of those minimal right ideals, and
  every minimal right ideal lies in `A`, so the right socle is `A`.
* `A` is nonzero, `1` is not in `A`, and `x * x - x` is in `A` for every `x` in `R`.
-/

namespace OMA.P_mo_267367

open OMA.S_mo_267367

lemma ring1 {A : Type} [Ring A] (f g : A) : f * g = f * (g - 1) + f := by
  rw [mul_sub, mul_one, sub_add_cancel]

lemma ring2 {A : Type} [Ring A] (f g : A) : f * g = (f - 1) * g + g := by
  rw [sub_mul, one_mul, sub_add_cancel]

lemma ring3 {A : Type} [Ring A] (f g : A) :
    f * g - 1 = (f - 1) * (g - 1) + (f - 1) + (g - 1) := by
  simp only [sub_mul, mul_sub, mul_one, one_mul]
  abel

lemma ring4 {A : Type} [Ring A] (x : A) : x * x - x = (x - 1) * (x - 1) + (x - 1) := by
  simp only [sub_mul, mul_sub, mul_one, one_mul]
  abel

lemma ring5 {A : Type} [Ring A] (h : (1 : A) + 1 = 0) (f g : A) :
    f + g = (f - 1) + (g - 1) := by
  have h3 : f + g = (f - 1) + (g - 1) + ((1 : A) + 1) := by abel
  rw [h3, h, add_zero]

lemma ring6 {A : Type} [Ring A] (h : (1 : A) + 1 = 0) (f : A) : -f - 1 = -(f - 1) := by
  have h3 : -f - 1 = -(f - 1) - ((1 : A) + 1) := by abel
  rw [h3, h, sub_zero]

lemma ring7 {A : Type} [Ring A] (x : A) : x * x - x = x * x + -x := by
  abel

abbrev V : Type := ℕ →₀ ZMod 2

abbrev E : Type := Module.End (ZMod 2) V

/-- `g` kills the basis vectors `e k`, `N ≤ k`, and maps into the span of the `e i`, `i < N`. -/
def Blk (N : ℕ) (g : E) : Prop :=
  (∀ k, N ≤ k → g (Finsupp.single k 1) = 0) ∧ ∀ v k, N ≤ k → g v k = 0

/-- The matrix unit sending `v` to `v j • e i`. -/
noncomputable def mu (i j : ℕ) : E := (Finsupp.lsingle i) ∘ₗ (Finsupp.lapply j)

lemma mu_apply (i j : ℕ) (v : V) : mu i j v = Finsupp.single i (v j) := rfl

lemma zmod2 : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide

lemma two_eq : (1 : E) + 1 = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  rw [← two_smul (ZMod 2) (1 : E), h, zero_smul]

lemma ext_basis (f : E) (h : ∀ k, f (Finsupp.single k 1) = 0) : f = 0 := by
  apply Finsupp.lhom_ext
  intro a b
  rw [← Finsupp.smul_single_one, map_smul, h a, smul_zero]
  simp

lemma Blk.mono {N M : ℕ} {g : E} (h : Blk N g) (hNM : N ≤ M) : Blk M g :=
  ⟨fun k hk => h.1 k (hNM.trans hk), fun v k hk => h.2 v k (hNM.trans hk)⟩

lemma Blk_zero (N : ℕ) : Blk N (0 : E) :=
  ⟨fun _ _ => by simp, fun _ _ _ => by simp⟩

lemma Blk.add {N : ℕ} {g h : E} (hg : Blk N g) (hh : Blk N h) : Blk N (g + h) :=
  ⟨fun k hk => by simp [hg.1 k hk, hh.1 k hk], fun v k hk => by simp [hg.2 v k hk, hh.2 v k hk]⟩

lemma Blk.neg {N : ℕ} {g : E} (hg : Blk N g) : Blk N (-g) :=
  ⟨fun k hk => by simp [hg.1 k hk], fun v k hk => by simp [hg.2 v k hk]⟩

lemma Blk.mul {N M : ℕ} {g h : E} (hg : Blk N g) (hh : Blk M h) : Blk (max N M) (g * h) :=
  ⟨fun k hk => by
      have h0 := hh.1 k (le_trans (le_max_right _ _) hk)
      show g (h (Finsupp.single k 1)) = 0
      rw [h0, map_zero],
    fun v k hk => hg.2 (h v) k (le_trans (le_max_left _ _) hk)⟩

lemma Blk_mu (i j : ℕ) : Blk (max i j + 1) (mu i j) :=
  ⟨fun k hk => by
      have hkj : k ≠ j := by omega
      rw [mu_apply, Finsupp.single_eq_of_ne hkj.symm, Finsupp.single_zero],
    fun v k hk => by
      have hik : i ≠ k := by omega
      rw [mu_apply, Finsupp.single_eq_of_ne hik.symm]⟩

/-- The scalars plus the finite matrices. -/
def Rsub : Subring E where
  carrier := {f | ∃ N, Blk N f ∨ Blk N (f - 1)}
  mul_mem' := by
    rintro f g ⟨N, hf⟩ ⟨M, hg⟩
    refine ⟨max N M, ?_⟩
    rcases hf with hf | hf <;> rcases hg with hg | hg
    · exact Or.inl (hf.mul hg)
    · left
      have e : f * g = f * (g - 1) + f := ring1 f g
      rw [e]
      exact (hf.mul hg).add (hf.mono (le_max_left _ _))
    · left
      have e : f * g = (f - 1) * g + g := ring2 f g
      rw [e]
      exact (hf.mul hg).add (hg.mono (le_max_right _ _))
    · right
      have e : f * g - 1 = (f - 1) * (g - 1) + (f - 1) + (g - 1) := ring3 f g
      rw [e]
      exact ((hf.mul hg).add (hf.mono (le_max_left _ _))).add (hg.mono (le_max_right _ _))
  one_mem' := by
    have h : (1 : E) - 1 = 0 := sub_self (1 : E)
    exact ⟨0, Or.inr (h ▸ Blk_zero 0)⟩
  add_mem' := by
    rintro f g ⟨N, hf⟩ ⟨M, hg⟩
    refine ⟨max N M, ?_⟩
    rcases hf with hf | hf <;> rcases hg with hg | hg
    · exact Or.inl ((hf.mono (le_max_left _ _)).add (hg.mono (le_max_right _ _)))
    · right
      have e : f + g - 1 = f + (g - 1) := by abel
      rw [e]
      exact (hf.mono (le_max_left _ _)).add (hg.mono (le_max_right _ _))
    · right
      have e : f + g - 1 = (f - 1) + g := by abel
      rw [e]
      exact (hf.mono (le_max_left _ _)).add (hg.mono (le_max_right _ _))
    · left
      have e : f + g = (f - 1) + (g - 1) := ring5 two_eq f g
      rw [e]
      exact (hf.mono (le_max_left _ _)).add (hg.mono (le_max_right _ _))
  zero_mem' := ⟨0, Or.inl (Blk_zero 0)⟩
  neg_mem' := by
    rintro f ⟨N, hf⟩
    refine ⟨N, ?_⟩
    rcases hf with hf | hf
    · exact Or.inl hf.neg
    · right
      have e : -f - 1 = -(f - 1) := ring6 two_eq f
      rw [e]
      exact hf.neg

abbrev R : Type := ↥Rsub

noncomputable def muR (i j : ℕ) : R := ⟨mu i j, ⟨max i j + 1, Or.inl (Blk_mu i j)⟩⟩

lemma coe_smul_op (r : Rᵐᵒᵖ) (x : R) : ((r • x : R) : E) = (x : E) * (r.unop : E) := rfl

lemma muR_ne_zero (i : ℕ) : muR i i ≠ 0 := by
  intro h0
  have h1 := congrArg (fun z : R => (z : E) (Finsupp.single i 1)) h0
  simp [muR, mu_apply] at h1

lemma exists_basis_ne {x : R} (hx : x ≠ 0) : ∃ m, (x : E) (Finsupp.single m 1) ≠ 0 := by
  by_contra hcon
  exact hx (Subtype.ext (ext_basis _ fun k => by_contra fun hk => hcon ⟨k, hk⟩))

/-- The elements of `R` whose image lies in the line spanned by `e i`. -/
def Jid (i : ℕ) : Submodule Rᵐᵒᵖ R where
  carrier := {x | ∀ v k, k ≠ i → (x : E) v k = 0}
  add_mem' := by
    intro x y hx hy v k hk
    have h1 := hx v k hk
    have h2 := hy v k hk
    simp [h1, h2]
  zero_mem' := by
    intro v k _
    simp
  smul_mem' := by
    intro r x hx v k hk
    rw [coe_smul_op]
    exact hx _ k hk

/-- The finite matrices: a right ideal of `R`. -/
def Aid : Submodule Rᵐᵒᵖ R where
  carrier := {x | ∃ N, Blk N (x : E)}
  add_mem' := by
    rintro x y ⟨N, hx⟩ ⟨M, hy⟩
    exact ⟨max N M, (hx.mono (le_max_left _ _)).add (hy.mono (le_max_right _ _))⟩
  zero_mem' := ⟨0, Blk_zero 0⟩
  smul_mem' := by
    rintro r x ⟨N, hx⟩
    obtain ⟨M, hr⟩ := r.unop.2
    refine ⟨max N M, ?_⟩
    rw [coe_smul_op]
    rcases hr with hr | hr
    · exact hx.mul hr
    · have e : (x : E) * (r.unop : E) = (x : E) * ((r.unop : E) - 1) + x :=
        ring1 (A := E) (x : E) (r.unop : E)
      rw [e]
      exact (hx.mul hr).add (hx.mono (le_max_left _ _))

lemma muR_mem_Jid (i : ℕ) (x : R) : muR i i * x ∈ Jid i := by
  intro v k hk
  show (mu i i ((x : E) v)) k = 0
  rw [mu_apply, Finsupp.single_eq_of_ne hk]

lemma isAtom_Jid (i : ℕ) : IsAtom (Jid i) := by
  refine ⟨fun hbot => ?_, fun J hJ => ?_⟩
  · have h1 : muR i i * 1 ∈ Jid i := muR_mem_Jid i 1
    rw [hbot, mul_one] at h1
    exact muR_ne_zero i ((Submodule.mem_bot _).1 h1)
  · by_contra hJ0
    obtain ⟨x, hxJ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
    have hxi : x ∈ Jid i := hJ.le hxJ
    obtain ⟨m, hm⟩ := exists_basis_ne hx0
    have hxm : (x : E) (Finsupp.single m 1) = Finsupp.single i 1 := by
      apply Finsupp.ext
      intro k
      by_cases hk : k = i
      · subst hk
        have hne : (x : E) (Finsupp.single m 1) k ≠ 0 := by
          intro h0
          apply hm
          apply Finsupp.ext
          intro k'
          by_cases hk' : k' = k
          · subst hk'
            simpa using h0
          · simpa using hxi _ k' hk'
        rw [zmod2 _ hne, Finsupp.single_eq_same]
      · rw [hxi _ k hk, Finsupp.single_eq_of_ne hk]
    have hle : Jid i ≤ J := by
      intro z hz
      have hzv : ∀ v, (z : E) v = Finsupp.single i ((z : E) v i) := by
        intro v
        apply Finsupp.ext
        intro k
        by_cases hk : k = i
        · subst hk
          rw [Finsupp.single_eq_same]
        · rw [hz v k hk, Finsupp.single_eq_of_ne hk]
      have e : z = MulOpposite.op (muR m i * z) • x := by
        apply Subtype.ext
        apply LinearMap.ext
        intro v
        rw [coe_smul_op]
        show (z : E) v = (x : E) (mu m i ((z : E) v))
        rw [mu_apply, ← Finsupp.smul_single_one m, map_smul, hxm, Finsupp.smul_single_one]
        exact hzv v
      rw [e]
      exact J.smul_mem _ hxJ
    exact absurd (lt_of_lt_of_le hJ hle) (lt_irrefl _)

lemma Jid_le_socle (i : ℕ) : Jid i ≤ rightSocle R := by
  show Jid i ≤ sSup {I : Submodule Rᵐᵒᵖ R | IsAtom I}
  exact le_sSup (isAtom_Jid i)

lemma img_mem_socle : ∀ (N : ℕ) (x : R), (∀ v k, N ≤ k → (x : E) v k = 0) → x ∈ rightSocle R
  | 0, x, h => by
    have h0 : x = 0 := by
      apply Subtype.ext
      apply LinearMap.ext
      intro v
      apply Finsupp.ext
      intro k
      simpa using h v k (Nat.zero_le k)
    rw [h0]
    exact Submodule.zero_mem _
  | N + 1, x, h => by
    have h1 : muR N N * x ∈ rightSocle R := Jid_le_socle N (muR_mem_Jid N x)
    have h2 : x - muR N N * x ∈ rightSocle R := by
      apply img_mem_socle N
      intro v k hk
      show ((x : E) v - mu N N ((x : E) v)) k = 0
      rw [mu_apply, Finsupp.sub_apply]
      rcases Nat.eq_or_lt_of_le hk with hkN | hlt
      · subst hkN
        rw [Finsupp.single_eq_same, sub_self]
      · have hne : k ≠ N := by omega
        rw [h v k hlt, Finsupp.single_eq_of_ne hne, sub_self]
    have h3 := Submodule.add_mem _ h2 h1
    rwa [sub_add_cancel] at h3

lemma Aid_le_socle : Aid ≤ rightSocle R := by
  rintro x ⟨N, hx⟩
  exact img_mem_socle N x hx.2

lemma socle_le_Aid : rightSocle R ≤ Aid := by
  apply sSup_le
  intro I hI
  have hI' : IsAtom I := hI
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI'.1
  obtain ⟨k, hk⟩ := exists_basis_ne hx0
  have hyI : x * muR k k ∈ I := I.smul_mem (MulOpposite.op (muR k k)) hxI
  have hyA : x * muR k k ∈ Aid := by
    obtain ⟨N, hx⟩ := x.2
    refine ⟨max N (max k k + 1), ?_⟩
    show Blk _ ((x : E) * mu k k)
    rcases hx with hx | hx
    · exact hx.mul (Blk_mu k k)
    · have e : (x : E) * mu k k = ((x : E) - 1) * mu k k + mu k k :=
        ring2 (A := E) (x : E) (mu k k)
      rw [e]
      exact (hx.mul (Blk_mu k k)).add ((Blk_mu k k).mono (le_max_right _ _))
  have hy0 : x * muR k k ≠ 0 := by
    intro h0
    apply hk
    have h1 := congrArg (fun z : R => (z : E) (Finsupp.single k 1)) h0
    have h2 : (x : E) (mu k k (Finsupp.single k 1)) = 0 := h1
    rwa [mu_apply, Finsupp.single_eq_same] at h2
  rcases hI'.le_iff.1 (inf_le_left : I ⊓ Aid ≤ I) with h | h
  · have hmem : x * muR k k ∈ I ⊓ Aid := ⟨hyI, hyA⟩
    rw [h] at hmem
    exact absurd ((Submodule.mem_bot _).1 hmem) hy0
  · rw [← h]
    exact inf_le_right

lemma prime_R (a b : R) (h : ∀ r : R, a * r * b = 0) : a = 0 ∨ b = 0 := by
  by_contra hne
  obtain ⟨ha, hb⟩ := not_or.1 hne
  obtain ⟨i, hi⟩ := exists_basis_ne ha
  have hb' : ∃ v m, (b : E) v m ≠ 0 := by
    by_contra hcon
    apply hb
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    apply Finsupp.ext
    intro m
    have hvm : (b : E) v m = 0 := by_contra fun hne => hcon ⟨v, m, hne⟩
    simpa using hvm
  obtain ⟨v, m, hm⟩ := hb'
  have h1 := congrArg (fun z : R => (z : E) v) (h (muR i m))
  have h2 : (a : E) (mu i m ((b : E) v)) = 0 := h1
  rw [mu_apply, zmod2 _ hm] at h2
  exact hi h2

end OMA.P_mo_267367

theorem OMA.solution : type_of% @OMA.S_mo_267367.main := by
  refine ⟨OMA.P_mo_267367.R, inferInstance, OMA.P_mo_267367.prime_R, ?_, ?_, ?_⟩
  · intro h
    have h1 : OMA.P_mo_267367.muR 0 0 * 1 ∈ OMA.S_mo_267367.rightSocle OMA.P_mo_267367.R :=
      OMA.P_mo_267367.Jid_le_socle 0 (OMA.P_mo_267367.muR_mem_Jid 0 1)
    rw [h, mul_one] at h1
    exact OMA.P_mo_267367.muR_ne_zero 0 ((Submodule.mem_bot _).1 h1)
  · intro h
    have h1 : (1 : OMA.P_mo_267367.R) ∈ OMA.P_mo_267367.Aid :=
      OMA.P_mo_267367.socle_le_Aid (h ▸ Submodule.mem_top)
    obtain ⟨N, hN⟩ := h1
    have h2 : (Finsupp.single N 1 : OMA.P_mo_267367.V) = 0 := hN.1 N le_rfl
    simp at h2
  · intro x
    apply OMA.P_mo_267367.Aid_le_socle
    obtain ⟨N, hx⟩ := x.2
    refine ⟨max N N, ?_⟩
    show OMA.P_mo_267367.Blk _ ((x : OMA.P_mo_267367.E) * x - x)
    rcases hx with hx | hx
    · have e : (x : OMA.P_mo_267367.E) * x - x = (x : OMA.P_mo_267367.E) * x + -x :=
        OMA.P_mo_267367.ring7 (A := OMA.P_mo_267367.E) (x : OMA.P_mo_267367.E)
      rw [e]
      exact (hx.mul hx).add (hx.neg.mono (le_max_left _ _))
    · have e : (x : OMA.P_mo_267367.E) * x - x
          = ((x : OMA.P_mo_267367.E) - 1) * (x - 1) + (x - 1) :=
        OMA.P_mo_267367.ring4 (A := OMA.P_mo_267367.E) (x : OMA.P_mo_267367.E)
      rw [e]
      exact (hx.mul hx).add (hx.mono (le_max_left _ _))
