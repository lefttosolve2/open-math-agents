import OMAStatements.S_mo_38565

-- MathOverflow 38565; Lean statement: @max-otc. Known theorem: F. Gandini,
-- Degree bounds for invariant skew polynomials, arXiv:2108.01767.
-- Lean implementation: Hermes. See README for the double averaging argument.
namespace Mo38565
open ExteriorAlgebra
variable {K V G : Type} [Field K] [AddCommGroup V] [Module K V] [Group G]
abbrev E (K V : Type) [Field K] [AddCommGroup V] [Module K V] := ExteriorAlgebra K V
variable (K) in
noncomputable def word (l : List V) : E K V := (l.map (ι K)).prod
private theorem swapWord (v : V) (l : List V) :
    word K l * ι K v = ((-1:K)^l.length) • (ι K v * word K l) := by
  induction l with
  | nil => simp [word]
  | cons a l ih =>
    have h := eq_neg_of_add_eq_zero_left (ι_add_mul_swap (R:=K) a v)
    change (ι K a * word K l) * ι K v = _
    simp only [List.length_cons, pow_succ, mul_neg, mul_one, neg_smul]
    rw [mul_assoc, ih, mul_smul_comm, ← mul_assoc, h, neg_mul, smul_neg]
    simp [word, mul_assoc]

variable (ρ : G →* (V →ₗ[K] V))
noncomputable def actWord (g : G) (l : List V) : E K V := word K (l.map (ρ g))
private theorem actWord_append (g : G) (l m : List V) :
    actWord ρ g (l++m) = actWord ρ g l * actWord ρ g m := by simp [actWord, word]
private theorem swapAct (g : G) (l : List V) (v : V) :
    actWord ρ g l * ι K v = ((-1:K)^l.length) • (ι K v * actWord ρ g l) := by
  simpa [actWord] using swapWord (K:=K) v (l.map (ρ g))

variable [Fintype G]
private noncomputable def D (k h : G) (r : List (G × V)) : E K V :=
  (r.map fun p => ι K (ρ k p.2) - ι K (ρ h (ρ p.1 p.2))).prod
private noncomputable def A (a b : List V) (r : List (G × V)) : E K V :=
  ∑ k : G, ∑ h : G, actWord ρ k a * actWord ρ h b * D ρ k h r
private theorem step (a b : List V) (g : G) (v : V) (r : List (G × V)) :
  A ρ a b ((g,v)::r) = ((-1:K)^b.length) • A ρ (a++[v]) b r - A ρ a (b++[ρ g v]) r := by
  unfold A
  simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, actWord_append]
  apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro h _
  have e (j:G) (u:V) : actWord ρ j [u] = ι K (ρ j u) := by simp [actWord, word]
  simp only [e, D, List.map_cons, List.prod_cons]
  simp only [← mul_assoc, mul_sub]
  rw [mul_assoc (actWord ρ k a) (actWord ρ h b) (ι K (ρ k v)), swapAct,
    mul_smul_comm, sub_mul, smul_mul_assoc]; simp [mul_assoc]
private theorem terminalA (a b : List V) : A ρ a b [] =
    (∑ k : G, actWord ρ k a) * (∑ h : G, actWord ρ h b) := by
  simp [A, D, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
private theorem vanish (a : List V) (r : List (G × V)) (hr : ∀ g, g ∈ r.map Prod.fst) :
    A ρ a [] r = 0 := by
  unfold A
  apply Finset.sum_eq_zero; intro k _; apply Finset.sum_eq_zero; intro h _
  suffices D ρ k h r = 0 by simp [this]
  obtain ⟨⟨g,v⟩, hv, hg⟩ := List.mem_map.mp (hr (h⁻¹*k))
  change g = _ at hg; subst g
  apply List.prod_eq_zero; apply List.mem_map.mpr
  refine ⟨_,hv,?_⟩
  change ι K (ρ k v) - ι K (ρ h (ρ (h⁻¹*k) v)) = 0
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left, sub_self]

private theorem branch (S : Subalgebra K (E K V)) (n : ℕ)
    (ih : ∀ l : List V, l.length < n → (∑ k : G, actWord ρ k l) ∈ S)
    (r : List (G × V)) (a b : List V) (ha : 0 < a.length) (hb : 0 < b.length)
    (hn : a.length+b.length+r.length=n) : A ρ a b r ∈ S := by
  induction r generalizing a b with
  | nil => rw [terminalA]; exact S.mul_mem (ih a (by simp at hn; omega)) (ih b (by simp at hn; omega))
  | cons p r ih' =>
    obtain ⟨g,v⟩ := p
    rw [step]; apply S.sub_mem; apply S.smul_mem
    · apply ih' <;> simp_all <;> omega
    · apply ih' <;> simp_all <;> omega
private theorem emptyBranch (S : Subalgebra K (E K V)) (n : ℕ)
    (ih : ∀ l : List V, l.length < n → (∑ k : G, actWord ρ k l) ∈ S)
    (r : List (G × V)) (a : List V) (ha : 0 < a.length)
    (hn : a.length+r.length=n) (hA : A ρ a [] r ∈ S) :
    A ρ (a ++ r.map Prod.snd) [] [] ∈ S := by
  induction r generalizing a with
  | nil => simpa using hA
  | cons p r ih' =>
    obtain ⟨g,v⟩ := p
    rw [step] at hA
    simp only [List.length_nil, pow_zero, one_smul] at hA
    have hB := branch ρ S n ih r a [ρ g v] ha (by simp) (by simp_all; omega)
    have hh := S.add_mem hA hB
    simp only [List.nil_append, sub_add_cancel] at hh
    simpa using ih' (a++[v]) (by simp) (by simp_all; omega) hh

private abbrev fixed (x : E K V) := ∀ g, ExteriorAlgebra.map (ρ g) x = x
private noncomputable def S := Algebra.adjoin K {x : E K V | fixed ρ x ∧ ∃ i : ℕ, 1 ≤ i ∧ i ≤ Nat.card G ∧ x ∈ (LinearMap.range (ι K : V →ₗ[K] E K V)) ^ i}
private theorem degree (g : G) (l : List V) : actWord ρ g l ∈ (LinearMap.range (ι K : V →ₗ[K] E K V)) ^ l.length := by
  induction l with
  | nil => simp [actWord, word]
  | cons a l ih => rw [List.length_cons, pow_succ']; exact Submodule.mul_mem_mul ⟨_,rfl⟩ ih
private theorem orbitFixed (l : List V) : fixed ρ (∑ g, actWord ρ g l) := by
  intro k; rw [map_sum]; apply Fintype.sum_equiv (Equiv.mulLeft k); intro g
  simp [actWord, word, map_list_prod, List.map_map, Function.comp_def, Module.End.mul_apply]
private theorem orbitMem [CharZero K] (l : List V) : (∑ g, actWord ρ g l) ∈ S ρ := by
  classical
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h n ih =>
    by_cases hz : l = []
    · subst l; simp [actWord, word]
    by_cases hs : n ≤ Nat.card G
    · exact Algebra.subset_adjoin ⟨orbitFixed ρ l, n, by have := List.length_pos_iff.mpr hz; omega, hs, hn ▸ Submodule.sum_mem _ (fun i _ => degree ρ i l)⟩
    let d := Fintype.card G
    let a := l.take (n-d)
    let t := l.drop (n-d)
    let gs := (Finset.univ : Finset G).toList
    let r := gs.zip t
    have hd : d < n := by simpa [d, Nat.card_eq_fintype_card] using Nat.lt_of_not_ge hs
    have ht : t.length = d := by simp [t,hn]; omega
    have hg : gs.length = d := by simp [gs,d]
    have hr₁ : r.map Prod.fst = gs := List.map_fst_zip (by omega)
    have hr₂ : r.map Prod.snd = t := List.map_snd_zip (by omega)
    have ha : 0 < a.length := by simp [a,hn]; omega
    have hh := emptyBranch ρ (S ρ) n (fun w hw => ih _ hw w rfl) r a ha
      (by simp [a,r,hg,ht,hn]; omega) (by rw [vanish ρ a r (by simp [hr₁,gs])]; exact (S ρ).zero_mem)
    rw [hr₂, show a++t=l from List.take_append_drop ..,terminalA] at hh
    have hnz : IsUnit (Fintype.card G : K) := isUnit_iff_ne_zero.mpr (by exact_mod_cast Fintype.card_ne_zero)
    apply ((S ρ).toSubmodule.smul_mem_iff_of_isUnit hnz).mp
    simp [actWord, word, Nat.cast_smul_eq_nsmul] at hh ⊢
    rw [Nat.cast_comm]; exact hh

private theorem reynolds [CharZero K] (x : E K V) :
    ∀ a : List V, (∑ g, actWord ρ g a * ExteriorAlgebra.map (ρ g) x) ∈ S ρ := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap c =>
    intro a
    simpa [← Finset.sum_mul] using (S ρ).mul_mem (orbitMem ρ a) ((S ρ).algebraMap_mem c)
  | add x y hx hy => intro a; simpa [mul_add, Finset.sum_add_distrib] using (S ρ).add_mem (hx a) (hy a)
  | ι_mul x v hx =>
    intro a
    change (∑ g, actWord ρ g a * ExteriorAlgebra.map (ρ g) (ι K v * x)) ∈ _
    simpa [actWord_append,actWord,word,mul_assoc] using hx (a++[v])

theorem whole : ∀ (K : Type) [Field K] [CharZero K]
      (G : Type) [Group G] [Finite G]
      (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (ρ : G →* (V →ₗ[K] V)),
      {x : ExteriorAlgebra K V | ∀ g : G, ExteriorAlgebra.map (ρ g) x = x} =
        (Algebra.adjoin K
          {x : ExteriorAlgebra K V |
            (∀ g : G, ExteriorAlgebra.map (ρ g) x = x) ∧
            ∃ i : ℕ, 1 ≤ i ∧ i ≤ Nat.card G ∧
              x ∈ (LinearMap.range (ExteriorAlgebra.ι K : V →ₗ[K] ExteriorAlgebra K V)) ^ i} :
          Set (ExteriorAlgebra K V)) := by
  intro K _ _ G _ _ V _ _ _ ρ
  classical
  let := Fintype.ofFinite G
  ext x; constructor
  · intro hx
    change fixed ρ x at hx
    change x ∈ S ρ
    have h := reynolds ρ x []
    have hnz : IsUnit (Fintype.card G : K) := isUnit_iff_ne_zero.mpr (by exact_mod_cast Fintype.card_ne_zero)
    apply ((S ρ).toSubmodule.smul_mem_iff_of_isUnit hnz).mp
    simpa [actWord,word,hx,Nat.cast_smul_eq_nsmul] using h
  · intro hx g
    apply Algebra.adjoin_induction (p := fun y _ => ExteriorAlgebra.map (ρ g) y = y) _ _ _ _ hx
    · exact fun y hy => hy.1 g
    · simp
    · intro _ _ _ _ h₁ h₂; simp [h₁,h₂]
    · intro _ _ _ _ h₁ h₂; simp [h₁,h₂]

end Mo38565

theorem OMA.solution : type_of% @OMA.S_mo_38565.main := Mo38565.whole
