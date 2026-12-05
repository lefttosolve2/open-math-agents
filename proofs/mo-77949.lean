import OMAStatements.S_mo_77949

theorem OMA.S_mo_77949.nbr_nonempty {V : Type*} [Fintype V] {k : ℕ}
    {F : V → Finset V} (hk : 1 ≤ k)
    (hF : ∀ v, v ∉ F v ∧ (F v).card = k) (u : V) :
    (OMA.S_mo_77949.nbr F u).Nonempty := by
  classical
  have hcard : 0 < (F u).card := by rw [(hF u).2]; omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard
  have huv : u ≠ v := by
    intro huv
    subst v
    exact (hF u).1 hv
  have hadj : OMA.S_mo_77949.Adj F u v := by
    exact ⟨huv, u, Or.inl rfl, Or.inr hv⟩
  exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩

theorem OMA.S_mo_77949.max_step {V : Type*} {s : Finset V} {q : V → ℝ} {M : ℝ}
    (hb : ∀ v, q v ≤ M) (he : (∑ v ∈ s, q v) = (s.card : ℝ) * M) : ∀ v ∈ s, q v = M := by
  have hz : ∑ v ∈ s, (M - q v) = 0 := by rw [Finset.sum_sub_distrib, he]; simp
  intro v hv
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ s) => sub_nonneg.mpr (hb i))).mp hz v hv
  linarith

theorem OMA.S_mo_77949.nbr_card_pos {V : Type*} [Fintype V] {k : ℕ}
    {F : V → Finset V} (hk : 1 ≤ k)
    (hF : ∀ v, v ∉ F v ∧ (F v).card = k) (u : V) :
    0 < (OMA.S_mo_77949.nbr F u).card := by
  exact Finset.card_pos.mpr (OMA.S_mo_77949.nbr_nonempty hk hF u)

theorem OMA.S_mo_77949.core_bridge {V : Type*} [Fintype V] [Nonempty V] {F : V → Finset V}
    (hd : ∀ u, 0 < (OMA.S_mo_77949.nbr F u).card)
    (hc : ∀ a b, Relation.ReflTransGen (OMA.S_mo_77949.Adj F) a b)
    {p : V → ℝ} (hp : OMA.S_mo_77949.Stationary F p) : ∃ c : ℝ, ∀ u, p u / ((OMA.S_mo_77949.nbr F u).card : ℝ) = c := by
  classical
  let q := fun u => p u / ((nbr F u).card : ℝ)
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ q Finset.univ_nonempty
  have hb : ∀ v, q v ≤ q a := fun v => ha v (Finset.mem_univ _)
  refine ⟨q a, fun u => ?_⟩
  change q u = q a
  induction hc a u with
  | refl => rfl
  | @tail b c hpath hbc ih =>
    have hd' : ((nbr F b).card : ℝ) ≠ 0 := by exact_mod_cast (hd b).ne'
    have he : (∑ v ∈ nbr F b, q v) = ((nbr F b).card : ℝ) * q a := by
      rw [← ih, ← hp.2.2 b]
      dsimp [q]
      field_simp
    exact max_step hb he c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc⟩)

theorem OMA.S_mo_77949.normalized_ratio {V : Type*} [Fintype V] {p d : V → ℝ} {c : ℝ}
    (hd : ∀ v, d v ≠ 0) (h : ∀ v, p v / d v = c) (hs : ∑ v, p v = 1) :
    ∀ u, p u = d u / ∑ v, d v := by
  have he : ∀ u, p u = c * d u := fun u => (div_eq_iff (hd u)).mp (h u)
  have htot : c * ∑ v, d v = 1 := by simpa only [Finset.mul_sum, ← he] using hs
  intro u
  have hn : (∑ v, d v) ≠ 0 := by intro hz; rw [hz, mul_zero] at htot; norm_num at htot
  apply (eq_div_iff hn).mpr
  rw [he, mul_comm c, mul_assoc, htot, mul_one]

open OMA.S_mo_77949 in
theorem OMA.solution : type_of% @OMA.S_mo_77949.main := by
  intro V _ _ k hk F hF hc
  classical
  let d := fun u => ((nbr F u).card : ℝ)
  have hd : ∀ u, 0 < (nbr F u).card := OMA.S_mo_77949.nbr_card_pos hk hF
  have hp : ∀ u, 0 < d u := fun u => by dsimp [d]; exact_mod_cast hd u
  let D := ∑ u, d u
  have hD : 0 < D := Finset.sum_pos (fun u _ => hp u) Finset.univ_nonempty
  refine ⟨fun u => d u / D, ⟨fun u => div_nonneg (hp u).le hD.le, ?_, ?_⟩, ?_⟩
  · rw [← Finset.sum_div]; exact div_self hD.ne'
  · intro u
    have he (v : V) : d v / D / ((nbr F v).card : ℝ) = 1 / D := by
      change d v / D / d v = 1 / D
      field_simp [(hp v).ne', hD.ne']
    simp_rw [he]
    rw [Finset.sum_const, nsmul_eq_mul]
    change d u / D = (nbr F u).card * (1 / D)
    rw [show (nbr F u).card = d u by rfl]
    ring
  · intro p h
    obtain ⟨c, hh⟩ := core_bridge hd hc h
    exact funext (normalized_ratio (fun v => (hp v).ne') hh h.2.1)
