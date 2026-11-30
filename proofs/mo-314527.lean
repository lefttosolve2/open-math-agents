import OMAStatements.S_mo_314527

open scoped BigOperators

open OMA.S_mo_314527

namespace BlindColoring

theorem relabel_comp {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (p : Pair n) :
    relabelPair σ (relabelPair τ p) = relabelPair (σ * τ) p := by
  apply Subtype.ext
  exact Sym2.map_map p.val

def relabelEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Pair n) where
  toFun := relabelPair σ
  invFun := relabelPair σ.symm
  left_inv p := by
    apply Subtype.ext
    change Sym2.map σ.symm (p.val.map σ) = p.val
    rw [Sym2.map_map, show (σ.symm : Fin n → Fin n) ∘ σ = id from
      funext (fun x => σ.symm_apply_apply x), Sym2.map_id, id_eq]
  right_inv p := by
    apply Subtype.ext
    change Sym2.map σ (p.val.map σ.symm) = p.val
    rw [Sym2.map_map, show (σ : Fin n → Fin n) ∘ σ.symm = id from
      funext (fun x => σ.apply_symm_apply x), Sym2.map_id, id_eq]

theorem exists_relabel {n : ℕ} (p q : Pair n) :
    ∃ σ : Equiv.Perm (Fin n), relabelPair σ p = q := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, hq⟩ := q
  induction p using Sym2.inductionOn with
  | _ a b =>
    induction q using Sym2.inductionOn with
    | _ c d =>
      have hab : a ≠ b := fun h => hp (Sym2.mk_isDiag_iff.2 h)
      have hcd : c ≠ d := fun h => hq (Sym2.mk_isDiag_iff.2 h)
      let τ := Equiv.swap a c
      have hτ : τ a = c := Equiv.swap_apply_left a c
      have ht : c ≠ τ b := fun h => hab (τ.injective (hτ.trans h))
      let ν := Equiv.swap (τ b) d
      have hν : ν c = c := Equiv.swap_apply_of_ne_of_ne ht hcd
      have hd : ν (τ b) = d := Equiv.swap_apply_left _ _
      refine ⟨τ.trans ν, Subtype.ext ?_⟩
      change Sym2.map (τ.trans ν) s(a, b) = s(c, d)
      simp [hτ, hν, hd]

theorem pair_card (n : ℕ) : Fintype.card (Pair n) = n.choose 2 := by
  rw [Sym2.card_subtype_not_diag, Fintype.card_fin]

theorem sum_relabel {n : ℕ} (f : Pair n → ℝ) (p : Pair n) :
    ∑ σ : Equiv.Perm (Fin n), f (relabelPair σ p) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (∑ q, f q) / (n.choose 2 : ℝ) := by
  classical
  let S (q : Pair n) := ∑ σ : Equiv.Perm (Fin n), f (relabelPair σ q)
  have hconst (q : Pair n) : S q = S p := by
    obtain ⟨τ, rfl⟩ := exists_relabel p q
    simpa only [S, relabel_comp, Equiv.coe_mulRight] using
      Equiv.sum_comp (Equiv.mulRight τ) (fun σ => f (relabelPair σ p))
  have hn : (n.choose 2 : ℝ) ≠ 0 := by
    rw [← pair_card]
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨p⟩).ne'
  apply (eq_div_iff hn).2
  calc
    S p * (n.choose 2 : ℝ) = ∑ q : Pair n, S q := by
      simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pair_card, mul_comm]
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ q : Pair n, f (relabelPair σ q) := Finset.sum_comm
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ q : Pair n, f q := by
      simp_rw [show ∀ σ : Equiv.Perm (Fin n),
        (∑ q, f (relabelPair σ q)) = ∑ q, f q from
        fun σ => Equiv.sum_comp (relabelEquiv σ) f]
      simp [nsmul_eq_mul]

theorem expectedRevenue_formula {n : ℕ} (w f : Pair n → ℝ) :
    expectedRevenue w f = (∑ p, w p) * (∑ p, f p) / (n.choose 2 : ℝ) := by
  classical
  unfold expectedRevenue
  have hσ : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_relabel]
  rw [← Finset.sum_mul]
  calc
    _ = ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) *
        ((∑ p, w p) * (∑ p, f p) / (n.choose 2 : ℝ)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hσ, one_mul]

theorem sum_edge {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∑ p : Pair n, edgeIndicator G p = (G.edgeSet.ncard : ℝ) := by
  classical
  let he : {p : Pair n // p.val ∈ G.edgeSet} ≃ G.edgeSet :=
    { toFun := fun p => ⟨p.val.val, p.property⟩
      invFun := fun e => ⟨⟨e.val, G.not_isDiag_of_mem_edgeSet e.property⟩, e.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard : (Finset.univ.filter (fun p : Pair n => p.val ∈ G.edgeSet)).card =
      G.edgeSet.ncard := by
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr he).trans (Nat.card_eq_fintype_card.symm)
  rw [← hcard]
  simp [edgeIndicator]

def differentColor {n k : ℕ} (c : Fin n → Fin k) : SimpleGraph (Fin n) where
  Adj a b := c a ≠ c b
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

theorem mono_or_different {n k : ℕ} (c : Fin n → Fin k) (p : Pair n) :
    monoIndicator c p = 1 - edgeIndicator (differentColor c) p := by
  classical
  obtain ⟨p, hp⟩ := p
  induction p using Sym2.inductionOn with
  | _ a b =>
    by_cases h : c a = c b <;>
      simp [monoIndicator, edgeIndicator, SimpleGraph.mem_edgeSet, differentColor, h]

theorem sum_mono {n k : ℕ} (c : Fin n → Fin k) :
    ∑ p : Pair n, monoIndicator c p = (n.choose 2 : ℝ) - ((differentColor c).edgeSet.ncard : ℝ) := by
  simp_rw [mono_or_different c]
  rw [Finset.sum_sub_distrib, sum_edge]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pair_card, mul_one]

theorem sum_revenue {n k : ℕ} (c : Fin n → Fin k) :
    ∑ p : Pair n, edgeRevenue c p =
      2 * (∑ p : Pair n, monoIndicator c p) - (n.choose 2 : ℝ) := by
  simp only [edgeRevenue, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, pair_card, mul_one]

theorem best_mono {n k : ℕ} (hk : 0 < k) (c : Fin n → Fin k) :
    (∑ p : Pair n, monoIndicator (color hk : Fin n → Fin k) p) ≤
      ∑ p : Pair n, monoIndicator c p := by
  classical
  have hcanon : differentColor (color hk : Fin n → Fin k) = SimpleGraph.turanGraph n k := by
    ext a b
    simp [differentColor, color, SimpleGraph.turanGraph_adj, ← Fin.val_inj]
  have hcf : (differentColor c).CliqueFree (k + 1) :=
    (show (differentColor c).Colorable k from
      ⟨SimpleGraph.Coloring.mk c (fun h => h)⟩).cliqueFree (Nat.lt_succ_self _)
  have hcard := (SimpleGraph.isTuranMaximal_turanGraph (n := n) hk).2 hcf
  have H (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
      G.edgeFinset.card = G.edgeSet.ncard := by rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [H, H, ← hcanon] at hcard
  simp only [sum_mono]
  exact sub_le_sub_left (Nat.cast_le.mpr hcard) _

theorem color_size {n k : ℕ} (hk : 0 < k) (i : Fin k) :
    Fintype.card {x : Fin n // color hk x = i} = n / k + if i.val < n % k then 1 else 0 := by
  let q := n / k
  let r := n % k
  let t := q + if i.val < r then 1 else 0
  have hn : q * k + r = n := by simpa [q, r, Nat.mul_comm] using Nat.div_add_mod n k
  have hr : r < k := Nat.mod_lt _ hk
  have hvalid (j : ℕ) : j * k + i.val < n ↔ j < t := by
    have hi := i.isLt
    by_cases h : i.val < r
    · simp only [t, if_pos h]
      constructor
      · intro hj
        by_contra! hj'
        have hb := Nat.mul_le_mul_right k hj'
        rw [Nat.add_mul, Nat.one_mul] at hb
        omega
      · intro hj
        have hb := Nat.mul_le_mul_right k (show j ≤ q by omega)
        omega
    · simp only [t, if_neg h, Nat.add_zero]
      constructor
      · intro hj
        by_contra! hj'
        have hb := Nat.mul_le_mul_right k hj'
        omega
      · intro hj
        have hb := Nat.mul_le_mul_right k (show j + 1 ≤ q by omega)
        rw [Nat.add_mul, Nat.one_mul] at hb
        omega
  let f (j : Fin t) : {x : Fin n // color hk x = i} :=
    ⟨⟨j.val * k + i.val, (hvalid _).2 j.isLt⟩, by
      apply Fin.ext
      change (j.val * k + i.val) % k = i.val
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have h := congrArg (fun x : {x : Fin n // color hk x = i} => x.val.val / k) hab
      change (a.val * k + i.val) / k = (b.val * k + i.val) / k at h
      simpa [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt i.isLt,
        Fin.val_inj] using h
    · intro x
      have hx : x.val.val % k = i.val := congrArg Fin.val x.property
      have hdecomp : (x.val.val / k) * k + i.val = x.val.val := by
        rw [← hx, Nat.mul_comm, Nat.div_add_mod]
      have hlt : x.val.val / k < t :=
        (hvalid _).1 (by rw [hdecomp]; exact x.val.isLt)
      exact ⟨⟨x.val.val / k, hlt⟩, Subtype.ext (Fin.ext hdecomp)⟩
  exact ((Fintype.card_congr (Equiv.ofBijective f hf)).symm.trans (Fintype.card_fin t))

end BlindColoring

open BlindColoring

theorem OMA.solution : type_of% @OMA.S_mo_314527.main := by
  intro n k m hk hkn hnm
  have hN : (n.choose 2 : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show 2 ≤ n by omega)).ne'
  refine ⟨color_size hk, ?_, ?_⟩
  · intro G hG
    rw [expectedRevenue_formula, sum_edge, hG, sum_revenue, gameValue]
    field_simp
  · intro G hG c
    rw [expectedRevenue_formula, sum_edge, hG, sum_revenue, gameValue]
    have hc := best_mono hk c
    have hm : (0 : ℝ) ≤ m := by positivity
    have hD : (0 : ℝ) < n.choose 2 := lt_of_le_of_ne (by positivity) (Ne.symm hN)
    calc
      _ = (2 * (∑ p : Pair n, monoIndicator (color hk) p) - (n.choose 2 : ℝ)) *
          (m : ℝ) / (n.choose 2 : ℝ) := by field_simp
      _ ≤ _ := by gcongr
