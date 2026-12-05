import OMAStatements.S_mo_181577

-- Problem: On a problem of sphere-packing for Reed-Solomon codes
-- Upstream: formal-conjectures statements/mo-181577.lean:0 (declaration OMA.S_mo_181577.main)
-- Credit: @joehalloweenflorida (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_181577.ProofRS

open OMA.S_mo_181577 Finset Polynomial

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Vectors with a prescribed support `S`. -/
theorem card_support_eq {n : ℕ} (S : Finset (Fin n)) :
    (univ.filter (fun v : Fin n → F => univ.filter (fun j => v j ≠ 0) = S)).card =
      (Fintype.card F - 1) ^ S.card := by
  have h : univ.filter (fun v : Fin n → F => univ.filter (fun j => v j ≠ 0) = S) =
      Fintype.piFinset (fun j => if j ∈ S then univ.erase (0 : F) else {0}) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro rfl j
      by_cases hj : v j = 0 <;> simp [hj]
    · intro hv
      ext j
      have := hv j
      by_cases hj : j ∈ S <;> simp_all
  rw [h, Fintype.card_piFinset]
  rw [show (∏ j : Fin n, (if j ∈ S then univ.erase (0 : F) else {0}).card) =
      ∏ j : Fin n, (if j ∈ S then Fintype.card F - 1 else 1) from
    prod_congr rfl fun j _ => by split_ifs <;> simp [card_erase_of_mem]]
  rw [prod_ite_mem, univ_inter, prod_const]

theorem card_norm_eq (n i : ℕ) :
    (univ.filter (fun v : Fin n → F => hammingNorm v = i)).card =
      n.choose i * (Fintype.card F - 1) ^ i := by
  rw [card_eq_sum_card_fiberwise (f := fun v : Fin n → F => univ.filter (fun j => v j ≠ 0))
    (t := powersetCard i univ)]
  · rw [sum_congr rfl (g := fun _ => (Fintype.card F - 1) ^ i)]
    · rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
    · intro S hS
      rw [mem_powersetCard] at hS
      rw [← hS.2, ← card_support_eq S]
      congr 1
      ext v
      simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      intro hv
      rw [hammingNorm, hv]
  · intro v hv
    rw [Finset.mem_coe, mem_filter] at hv
    rw [Finset.mem_coe, mem_powersetCard]
    exact ⟨subset_univ _, hv.2⟩

theorem card_dist_eq {n : ℕ} (c : Fin n → F) (i : ℕ) :
    (univ.filter (fun r : Fin n → F => hammingDist c r = i)).card =
      n.choose i * (Fintype.card F - 1) ^ i := by
  rw [← card_norm_eq n i]
  refine card_bij (fun r _ => -c + r) ?_ ?_ ?_
  · intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    rw [← hr, hammingDist_eq_hammingNorm]
  · intro a _ b _ h
    simpa using h
  · intro v hv
    refine ⟨c + v, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    rw [hammingDist_eq_hammingNorm, neg_add_cancel_left, hv]

theorem card_dist_le {n : ℕ} (c : Fin n → F) (e : ℕ) :
    (univ.filter (fun r : Fin n → F => hammingDist c r ≤ e)).card =
      ∑ i ∈ range (e + 1), n.choose i * (Fintype.card F - 1) ^ i := by
  rw [card_eq_sum_card_fiberwise (f := fun r => hammingDist c r) (t := range (e + 1))]
  · refine sum_congr rfl fun i hi => ?_
    rw [← card_dist_eq c i]
    congr 1
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_range] at hi ⊢
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by omega, h⟩
  · intro r hr
    simp only [mem_filter, mem_univ, true_and, coe_filter, Set.mem_setOf_eq] at hr
    simp only [coe_range, Set.mem_Iio]
    omega

/-- The code as a finset, with its size. -/
theorem card_RS {n k : ℕ} (α : Fin n → F) (hα : Function.Injective α) (hk : k + 1 ≤ n) :
    (RS n k α).ncard = Fintype.card F ^ (k + 1) := by
  let ev : degreeLT F (k + 1) → (Fin n → F) := fun p i => (p : F[X]).eval (α i)
  have hrange : Set.range ev = RS n k α := by
    ext c
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p, mem_degreeLT.mp p.2, fun i => rfl⟩
    · rintro ⟨p, hp, hc⟩
      exact ⟨⟨p, mem_degreeLT.mpr hp⟩, funext fun i => (hc i).symm⟩
  have hinj : Function.Injective ev := by
    intro p q h
    apply Subtype.ext
    refine Polynomial.eq_of_degree_sub_lt_of_eval_index_eq (s := univ) (v := α)
      (hα.injOn) ?_ (fun i _ => congrFun h i)
    have hm : (p : F[X]) - q ∈ degreeLT F (k + 1) := Submodule.sub_mem _ p.2 q.2
    rw [mem_degreeLT] at hm
    refine lt_of_lt_of_le hm ?_
    rw [card_univ, Fintype.card_fin]
    exact_mod_cast hk
  rw [← hrange, Set.ncard_range_of_injective hinj]
  rw [Nat.card_congr (degreeLTEquiv F (k + 1)).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin]

open Classical in
theorem sum_count {n k : ℕ} (α : Fin n → F) (P : (Fin n → F) → (Fin n → F) → Prop)
    [∀ c r, Decidable (P c r)] :
    ∑ r : Fin n → F, (Set.ncard {c : Fin n → F | c ∈ RS n k α ∧ P c r} : ℚ) =
      ∑ c ∈ (univ.filter (· ∈ RS n k α)), ((univ.filter (fun r => P c r)).card : ℚ) := by
  classical
  have h1 : ∀ r, (Set.ncard {c : Fin n → F | c ∈ RS n k α ∧ P c r} : ℚ) =
      ∑ c ∈ (univ.filter (· ∈ RS n k α)), if P c r then (1 : ℚ) else 0 := by
    intro r
    rw [sum_boole, ← Set.ncard_coe_finset]
    congr 2
    ext c
    simp
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_boole]

theorem main' : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n k e : ℕ) (α : Fin n → F),
    Function.Injective α → k + 1 ≤ n →
    (∑ r : Fin n → F, (Set.ncard {c : Fin n → F | c ∈ RS n k α ∧ hammingDist c r ≤ e} : ℚ))
        / (Fintype.card F : ℚ) ^ n
      = (Fintype.card F : ℚ) ^ (k + 1)
          * (∑ i ∈ Finset.range (e + 1), (n.choose i : ℚ) * ((Fintype.card F : ℚ) - 1) ^ i)
          / (Fintype.card F : ℚ) ^ n
    ∧
    (∑ r : Fin n → F, (Set.ncard {c : Fin n → F | c ∈ RS n k α ∧ hammingDist c r = e} : ℚ))
        / (Fintype.card F : ℚ) ^ n
      = (Fintype.card F : ℚ) ^ (k + 1) * ((n.choose e : ℚ) * ((Fintype.card F : ℚ) - 1) ^ e)
          / (Fintype.card F : ℚ) ^ n := by
  intro F _ _ _ n k e α hα hk
  classical
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hRS : ((univ.filter (· ∈ RS n k α)).card : ℚ) = (Fintype.card F : ℚ) ^ (k + 1) := by
    have hs : ((univ.filter (· ∈ RS n k α)) : Set (Fin n → F)) = RS n k α := by ext; simp
    rw [← Set.ncard_coe_finset, hs, card_RS α hα hk]
    push_cast; rfl
  constructor
  · rw [sum_count α (fun c r => hammingDist c r ≤ e)]
    simp_rw [card_dist_le]
    rw [sum_const, nsmul_eq_mul, hRS]
    push_cast [Nat.cast_sub hq]
    rfl
  · rw [sum_count α (fun c r => hammingDist c r = e)]
    simp_rw [card_dist_eq]
    rw [sum_const, nsmul_eq_mul, hRS]
    push_cast [Nat.cast_sub hq]
    rfl

end OMA.S_mo_181577.ProofRS

theorem OMA.solution : type_of% @OMA.S_mo_181577.main := OMA.S_mo_181577.ProofRS.main'
