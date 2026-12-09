import OMAStatements.S_mo_267367

open OMA.S_mo_267367
open MulOpposite

namespace OMA.P_mo_267367

abbrev K := ZMod 2
abbrev V := ℕ →₀ K
abbrev E := Module.End K V

def R : Subring E where
  carrier := {f | ∃ n : ℕ, ∃ c : K, ∀ v : V, ∀ i ≥ n, f v i = c * v i}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := by
    rintro a b ⟨n,c,h⟩ ⟨m,d,g⟩
    exact ⟨max n m,c+d, fun v i hi => by
      change a v i + b v i = _
      rw [h v i (le_trans (le_max_left ..) hi), g v i (le_trans (le_max_right ..) hi), add_mul]⟩
  neg_mem' := by
    rintro a ⟨n,c,h⟩
    exact ⟨n,-c, fun v i hi => by change -(a v i) = _; rw [h v i hi, neg_mul]⟩
  mul_mem' := by
    rintro a b ⟨n,c,h⟩ ⟨m,d,g⟩
    exact ⟨max n m,c*d, fun v i hi => by
      change a (b v) i = _
      rw [h (b v) i (le_trans (le_max_left ..) hi), g v i (le_trans (le_max_right ..) hi), mul_assoc]⟩

abbrev A := ↥R
def F (a : A) : Prop := ∃ n : ℕ, ∀ v : V, ∀ i ≥ n, a.val v i = 0

def J : Submodule Aᵐᵒᵖ A where
  carrier := {a | F a}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨n,h⟩ ⟨m,g⟩
    exact ⟨max n m, fun v i hi => by
      change a.val v i + b.val v i = 0
      rw [h v i (le_trans (le_max_left ..) hi), g v i (le_trans (le_max_right ..) hi), add_zero]⟩
  smul_mem' := by
    rintro r a ⟨n,h⟩
    exact ⟨n, fun v i hi => h (r.unop.val v) i hi⟩

noncomputable def rank (f : V →ₗ[K] K) (w : V) : A :=
  ⟨f.smulRight w, by
    obtain ⟨n,hn⟩ := Finset.exists_nat_subset_range w.support
    refine ⟨n,0,fun v i hi => ?_⟩
    have hw : w i = 0 := by
      by_contra h
      exact (not_lt_of_ge hi) (Finset.mem_range.mp (hn (Finsupp.mem_support_iff.mpr h)))
    simp [LinearMap.smulRight_apply, Finsupp.smul_apply, hw]⟩

lemma rank_apply (f : V →ₗ[K] K) (w v : V) : (rank f w).val v = f v • w := rfl

def row (j : ℕ) : Submodule Aᵐᵒᵖ A where
  carrier := {a | ∀ v : V, ∀ i ≠ j, a.val v i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb v i hi
    change a.val v i + b.val v i = 0
    rw [ha v i hi, hb v i hi, add_zero]
  smul_mem' := by
    intro r a ha v i hi
    exact ha (r.unop.val v) i hi

lemma row_rank (j : ℕ) (f : V →ₗ[K] K) : rank f (Finsupp.single j 1) ∈ row j := by
  intro v i hi
  simp [rank_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne hi]

lemma nonzero_coord {a : A} (ha : a ≠ 0) : ∃ v : V, ∃ i : ℕ, a.val v i ≠ 0 := by
  by_contra h
  push_neg at h
  apply ha
  apply Subtype.ext
  exact LinearMap.ext fun v => Finsupp.ext fun i => h v i

lemma one_of_ne_zero (x : K) (hx : x ≠ 0) : x = 1 := by
  have h : ∀ x : K, x ≠ 0 → x = 1 := by decide
  exact h x hx

lemma atom_row (j : ℕ) : IsAtom (row j) := by
  rw [isAtom_iff_le_of_ge]
  constructor
  · intro h
    have hm := row_rank j (Finsupp.lapply j)
    rw [h, Submodule.mem_bot] at hm
    have he := congrArg (fun a : A => a.val (Finsupp.single j 1) j) hm
    simp [rank_apply] at he
  · intro B hB hle a ha
    obtain ⟨b,hb,hbn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hB
    obtain ⟨v,i,hi⟩ := nonzero_coord hbn
    have hij : i = j := by
      by_contra h
      exact hi (hle hb v i h)
    subst i
    have hv : b.val v j = 1 := one_of_ne_zero _ hi
    let x := rank ((Finsupp.lapply j).comp a.val) v
    have hx : b * x = a := by
      apply Subtype.ext
      apply LinearMap.ext
      intro u
      apply Finsupp.ext
      intro k
      change b.val (x.val u) k = a.val u k
      simp only [x, rank_apply, LinearMap.comp_apply, Finsupp.lapply_apply, map_smul,
        Finsupp.smul_apply, smul_eq_mul]
      by_cases hk : k = j
      · subst k
        rw [hv, mul_one]
      · rw [hle hb v k hk, ha u k hk, mul_zero]
    rw [← hx]
    exact B.smul_mem (op x) hb

noncomputable def S : Submodule Aᵐᵒᵖ A := sSup {I : Submodule Aᵐᵒᵖ A | IsAtom I}

lemma row_le (j : ℕ) : row j ≤ S := le_sSup (atom_row j)

lemma finite_mem (a : A) (h : F a) : a ∈ S := by
  obtain ⟨n,hn⟩ := h
  induction n generalizing a with
  | zero =>
    have ha : a = 0 := Subtype.ext (LinearMap.ext fun v => Finsupp.ext fun i => hn v i (Nat.zero_le i))
    simpa [ha] using S.zero_mem
  | succ n ih =>
    let b := rank ((Finsupp.lapply n).comp a.val) (Finsupp.single n 1)
    have hb : b ∈ S := row_le n (row_rank n _)
    have hc : a - b ∈ S := ih (a-b) (fun v i hi => by
      change a.val v i - b.val v i = 0
      by_cases he : i = n
      · subst i
        simp [b, rank_apply, Finsupp.smul_apply]
      · rw [hn v i (by omega)]
        simp [b, rank_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne he])
    simpa using S.add_mem hc hb

lemma atom_le (B : Submodule Aᵐᵒᵖ A) (hB : IsAtom B) : B ≤ J := by
  obtain ⟨b,hb,hbn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hB.ne_bot
  obtain ⟨v,i,hi⟩ := nonzero_coord hbn
  let x := rank (Finsupp.lapply 0) v
  have hx : b*x ∈ B ⊓ J := by
    refine ⟨B.smul_mem (op x) hb, ?_⟩
    obtain ⟨n,hn⟩ := Finset.exists_nat_subset_range (b.val v).support
    refine ⟨n,fun u k hk => ?_⟩
    change b.val (x.val u) k = 0
    have hz : b.val v k = 0 := by
      by_contra h
      exact (not_lt_of_ge hk) (Finset.mem_range.mp (hn (Finsupp.mem_support_iff.mpr h)))
    simp [x, rank_apply, Finsupp.smul_apply, hz]
  have hne : B ⊓ J ≠ ⊥ := by
    intro h
    rw [h, Submodule.mem_bot] at hx
    have he := congrArg (fun a : A => a.val (Finsupp.single 0 1) i) hx
    change b.val (x.val (Finsupp.single 0 1)) i = 0 at he
    exact hi (by simpa [x, rank_apply] using he)
  exact le_trans ((isAtom_iff_le_of_ge.mp hB).2 _ hne inf_le_left) inf_le_right

end OMA.P_mo_267367

open OMA.P_mo_267367

theorem OMA.solution : type_of% @OMA.S_mo_267367.main := by
  classical
  have hSJ : S ≤ J := sSup_le fun B hB => atom_le B hB
  refine ⟨A, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h
    by_contra! hn
    obtain ⟨w,k,hk⟩ := nonzero_coord hn.1
    obtain ⟨v,i,hi⟩ := nonzero_coord hn.2
    let x := rank (Finsupp.lapply i) w
    have he := congrArg (fun a : A => a.val v k) (h x)
    change a.val (x.val (b.val v)) k = 0 at he
    exact hk (by simpa [x, rank_apply, one_of_ne_zero _ hi] using he)
  · exact fun h => (atom_row 0).ne_bot (le_bot_iff.mp (h ▸ row_le 0))
  · intro h
    change S = ⊤ at h
    have hm : (1 : A) ∈ S := by rw [h]; trivial
    obtain ⟨n,hn⟩ := hSJ hm
    have he := hn (Finsupp.single n 1) n le_rfl
    change Finsupp.single n (1 : K) n = 0 at he
    simp at he
  · intro r s hs
    apply finite_mem
    obtain ⟨n,hn⟩ := hSJ hs
    obtain ⟨m,c,hc⟩ := r.property
    exact ⟨max n m,fun v i hi => by
      change r.val (s.val v) i = 0
      rw [hc _ _ (le_trans (le_max_right ..) hi), hn _ _ (le_trans (le_max_left ..) hi), mul_zero]⟩
  · intro r
    apply finite_mem
    obtain ⟨n,c,hc⟩ := r.property
    have hid : ∀ x : K, x*x = x := by decide
    exact ⟨n,fun v i hi => by
      change r.val (r.val v) i - r.val v i = 0
      rw [hc (r.val v) i hi, hc v i hi, ← mul_assoc, hid, sub_self]⟩
