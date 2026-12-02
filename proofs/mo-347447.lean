import OMAStatements.S_mo_347447

/-!
Proof of MathOverflow #347447:
Attach a path of length 3 to each vertex of `ℤ` (`V = ℤ × Fin 4`).
- `T` is an infinite locally finite tree (`parent` decreases lexicographic weight `(k, n)`).
- Translation `(n, k) ↦ (n + 1, k)` is in `Aut(T)`, giving at most 4 orbits.
- The bounded adjacency operator `A` on `ℓ²(V, ℂ)` is self-adjoint, so `spectrum ℂ A ⊆ ℝ`.
- At `λ ∈ {-√2, 0, √2}`, `λ • 1 - A` has explicit bounded inverses linear in the spine shift `Z`.
- For each of the 4 real roots `μ` of `(μ - 2)(μ³ - 2μ) - (μ² - 1) = 0` (one in each interval
  separated by `-√2, 0, √2`), truncated eigenvector Weyl sequences show `μ ∈ spectrum ℂ A`.
- Therefore `spectrum ℂ A` has at least 4 distinct connected components.
-/

namespace OMA.Aux_mo_347447

open scoped InnerProductSpace BigOperators

abbrev V := ℤ × Fin 4
abbrev H := ↥(lp (fun _ : V => ℂ) 2)

/-! ### 1. The infinite comb tree `T` -/

def parent (v : V) : V :=
  match v.2 with
  | ⟨0, _⟩ => (v.1 - 1, 0)
  | ⟨1, _⟩ => (v.1, 0)
  | ⟨2, _⟩ => (v.1, 1)
  | ⟨3, _⟩ => (v.1, 2)

def weight (v : V) : Lex (ℕ × ℤ) := toLex (v.2.val, v.1)

lemma weight_parent_lt (u : V) : weight (parent u) < weight u := by
  rcases u with ⟨n, k⟩
  fin_cases k <;> simp [weight, parent, Prod.Lex.lt_iff]

def T : SimpleGraph V where
  Adj u v := v = parent u ∨ u = parent v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    have hlt := weight_parent_lt u
    rcases h with h | h <;> rw [← h] at hlt <;> exact lt_irrefl _ hlt⟩

lemma eq_parent_of_adj_of_weight_le {u v : V} (hadj : T.Adj u v)
    (hle : weight v ≤ weight u) : v = parent u := by
  rcases hadj with rfl | rfl
  · rfl
  · exact absurd (weight_parent_lt v) (not_lt.mpr hle)

lemma T_adj_parent (u : V) : T.Adj u (parent u) := Or.inl rfl

lemma T_reachable_spine (n : ℤ) : T.Reachable (n, 0) (0, 0) := by
  induction n using Int.induction_on with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    have h : T.Adj ((k : ℤ) + 1, 0) (k, 0) := Or.inl (by simp [parent])
    exact h.reachable.trans ih
  | pred k ih =>
    have h : T.Adj (-(k : ℤ) - 1, 0) (-k, 0) := Or.inr (by simp [parent])
    exact h.reachable.trans ih

lemma T_reachable_base (v : V) : T.Reachable v (v.1, 0) := by
  rcases v with ⟨n, k⟩
  fin_cases k
  · exact SimpleGraph.Reachable.refl _
  · exact (T_adj_parent (n, 1)).reachable
  · exact (T_adj_parent (n, 2)).reachable.trans (T_adj_parent (n, 1)).reachable
  · exact (T_adj_parent (n, 3)).reachable.trans
      ((T_adj_parent (n, 2)).reachable.trans (T_adj_parent (n, 1)).reachable)

lemma T_connected : T.Connected := by
  refine ⟨fun u v => ?_⟩
  exact ((T_reachable_base u).trans (T_reachable_spine u.1)).trans
    ((T_reachable_base v).trans (T_reachable_spine v.1)).symm

lemma T_isAcyclic : T.IsAcyclic := by
  intro v p hp
  have hne : p.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr p.start_mem_support⟩
  obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_max_image p.support.toFinset weight hne
  have hu : u ∈ p.support := List.mem_toFinset.mp hu_mem
  let q : T.Walk u u := p.rotate u hu
  have hq : q.IsCycle := hp.rotate hu
  have hq_max : ∀ w ∈ q.support, weight w ≤ weight u := fun w hw =>
    hu_max w (List.mem_toFinset.mpr ((p.mem_support_rotate_iff u hu).mp hw))
  have hlen : 3 ≤ q.length := hq.three_le_length
  cases hq_eq : q with
  | nil => simp [hq_eq] at hlen
  | cons h1 q1 =>
    rename_i w1
    have hw1 : w1 = parent u := eq_parent_of_adj_of_weight_le h1
      (hq_max w1 (by simp [hq_eq]))
    cases hqr_eq : q.reverse with
    | nil =>
      have : q.reverse.length = q.length := q.length_reverse
      simp [hqr_eq] at this
      omega
    | cons h2 q2 =>
      rename_i w2
      have hw2_mem : w2 ∈ q.support := by
        have hmem : w2 ∈ q.reverse.support := by simp [hqr_eq]
        simpa [SimpleGraph.Walk.support_reverse] using hmem
      have hw2 : w2 = parent u := eq_parent_of_adj_of_weight_le h2 (hq_max w2 hw2_mem)
      have hnodup : q.edges.Nodup := hq.edges_nodup
      have hedg1 : q.edges = s(u, w1) :: q1.edges := by simp [hq_eq]
      have hrev : q.edges.reverse = s(u, w2) :: q2.edges := by
        rw [← SimpleGraph.Walk.edges_reverse, hqr_eq]; rfl
      have hq1_ne : q1.edges ≠ [] := by
        intro hnil
        have : q.edges.length = 1 := by simp [hedg1, hnil]
        rw [SimpleGraph.Walk.length_edges] at this
        omega
      have hlast : s(u, w2) ∈ q1.edges := by
        have hgetLast : (s(u, w1) :: q1.edges).getLast (by simp) = s(u, w2) := by
          have := congrArg List.head? hrev
          rw [hedg1, List.head?_reverse, List.getLast?_eq_some_getLast (by simp)] at this
          simpa using this
        rw [List.getLast_cons hq1_ne] at hgetLast
        rw [← hgetLast]
        exact List.getLast_mem hq1_ne
      have he : s(u, w1) = s(u, w2) := by rw [hw1, hw2]
      rw [hedg1, List.nodup_cons] at hnodup
      exact hnodup.1 (he.symm ▸ hlast)

lemma T_isTree : T.IsTree := ⟨T_connected, T_isAcyclic⟩

/-! ### 2. Automorphisms and finitely many orbits -/

def shiftEquiv : V ≃ V where
  toFun v := (v.1 + 1, v.2)
  invFun v := (v.1 - 1, v.2)
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp

lemma parent_shift (v : V) : parent (shiftEquiv v) = shiftEquiv (parent v) := by
  rcases v with ⟨n, k⟩
  fin_cases k <;> simp [parent, shiftEquiv]

def shiftAut : T ≃g T where
  toEquiv := shiftEquiv
  map_rel_iff' := by
    intro u v
    simp only [T, parent_shift, shiftEquiv.injective.eq_iff]

lemma shiftAut_zpow_apply (n : ℤ) (v : V) : (shiftAut ^ n) v = (v.1 + n, v.2) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show (k : ℤ) + 1 = 1 + k by ring, zpow_add, zpow_one]
    change shiftAut ((shiftAut ^ (k : ℤ)) v) = _
    rw [ih]
    simp [shiftAut, shiftEquiv]
    ring
  | pred k ih =>
    rw [show -(k : ℤ) - 1 = (-1 : ℤ) + (-k) by ring, zpow_add, zpow_neg_one]
    change shiftAut.symm ((shiftAut ^ (-(k : ℤ))) v) = _
    rw [ih]
    simp [shiftAut, shiftEquiv]
    ring

lemma finite_orbits : Finite (MulAction.orbitRel.Quotient (T ≃g T) V) := by
  refine Finite.of_surjective
    (fun k : Fin 4 => Quotient.mk (MulAction.orbitRel (T ≃g T) V) (0, k)) ?_
  intro q
  refine Quotient.inductionOn q fun v => ?_
  refine ⟨v.2, Quotient.sound ?_⟩
  refine ⟨shiftAut ^ (-v.1), ?_⟩
  change (shiftAut ^ (-v.1)) v = (0, v.2)
  rw [shiftAut_zpow_apply]
  simp

/-! ### 3. Explicit finite neighbor sets -/

def neighborFinset (v : V) : Finset V :=
  match v.2 with
  | ⟨0, _⟩ => {(v.1 - 1, 0), (v.1 + 1, 0), (v.1, 1)}
  | ⟨1, _⟩ => {(v.1, 0), (v.1, 2)}
  | ⟨2, _⟩ => {(v.1, 1), (v.1, 3)}
  | ⟨3, _⟩ => {(v.1, 2)}

lemma neighborSet_eq_finset (v : V) : T.neighborSet v = (neighborFinset v : Set V) := by
  ext w
  rcases v with ⟨n, k⟩
  rcases w with ⟨m, j⟩
  fin_cases k <;> fin_cases j <;>
    simp [SimpleGraph.mem_neighborSet, T, parent, neighborFinset] <;> omega

lemma neighborSet_finite (v : V) : (T.neighborSet v).Finite := by
  rw [neighborSet_eq_finset]
  exact Finset.finite_toSet _

/-! ### 4. Bounded operators on `H = ℓ²(V, ℂ)` -/

lemma lp_two_norm_sq (f : H) : ‖f‖ ^ 2 = ∑' v : V, ‖f v‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) f
  simpa using h

lemma lp_two_summable (f : H) : Summable (fun v : V => ‖f v‖ ^ 2) := by
  have h : Memℓp (f : V → ℂ) 2 := f.2
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at h
  simpa using h

noncomputable def partialIsoFun (p : V → Prop) [DecidablePred p] (e : V ≃ V) (f : H) : H :=
  ⟨fun v => if p v then f (e v) else 0, by
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    have hs : Summable (fun v => ‖f (e v)‖ ^ 2) :=
      (Equiv.summable_iff e).mpr (lp_two_summable f)
    simpa using Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun v => by split_ifs <;> simp) hs⟩

noncomputable def partialIso (p : V → Prop) [DecidablePred p] (e : V ≃ V) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := partialIsoFun p e
      map_add' := fun f g => by
        ext v; simp only [partialIsoFun, lp.coeFn_add, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c f => by
        ext v; simp only [partialIsoFun, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }
    1
    (fun f => by
      rw [one_mul]
      have hsq : ‖partialIsoFun p e f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        rw [lp_two_norm_sq, lp_two_norm_sq]
        have hs : Summable (fun v => ‖f (e v)‖ ^ 2) :=
          (Equiv.summable_iff e).mpr (lp_two_summable f)
        calc
          ∑' v : V, ‖partialIsoFun p e f v‖ ^ 2
              ≤ ∑' v : V, ‖f (e v)‖ ^ 2 := by
                refine Summable.tsum_le_tsum (fun v => ?_) (lp_two_summable _) hs
                change ‖(if p v then f (e v) else 0 : ℂ)‖ ^ 2 ≤ ‖f (e v)‖ ^ 2
                split_ifs <;> simp
          _ = ∑' v : V, ‖f v‖ ^ 2 := Equiv.tsum_eq e (fun v => ‖f v‖ ^ 2)
      change ‖partialIsoFun p e f‖ ≤ ‖f‖
      nlinarith [norm_nonneg f, norm_nonneg (partialIsoFun p e f)])

@[simp]
lemma partialIso_apply (p : V → Prop) [DecidablePred p] (e : V ≃ V) (f : H) (v : V) :
    partialIso p e f v = if p v then f (e v) else 0 := rfl

noncomputable def Rop : H →L[ℂ] H := partialIso (fun _ => True) shiftEquiv
noncomputable def Lop : H →L[ℂ] H := partialIso (fun _ => True) shiftEquiv.symm
noncomputable def Zop : H →L[ℂ] H := Rop + Lop

def swapFin (i j : Fin 4) : V ≃ V where
  toFun v := (v.1, Equiv.swap i j v.2)
  invFun v := (v.1, Equiv.swap i j v.2)
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp

noncomputable def Eop (i j : Fin 4) : H →L[ℂ] H :=
  partialIso (fun v => v.2 = i) (swapFin i j)

@[simp] lemma Rop_apply (f : H) (n : ℤ) (k : Fin 4) :
    Rop f (n, k) = f (n + 1, k) := by simp [Rop, shiftEquiv]

@[simp] lemma Lop_apply (f : H) (n : ℤ) (k : Fin 4) :
    Lop f (n, k) = f (n - 1, k) := by simp [Lop, shiftEquiv]

@[simp] lemma Zop_apply (f : H) (n : ℤ) (k : Fin 4) :
    Zop f (n, k) = f (n + 1, k) + f (n - 1, k) := by
  simp [Zop]

@[simp] lemma Eop_apply (i j : Fin 4) (f : H) (n : ℤ) (k : Fin 4) :
    Eop i j f (n, k) = if k = i then f (n, j) else 0 := by
  simp only [Eop, partialIso_apply, swapFin, Equiv.coe_fn_mk]
  split_ifs with h
  · subst h; simp
  · rfl

noncomputable def A : H →L[ℂ] H :=
  Eop 0 0 ∘L Zop + Eop 0 1 + Eop 1 0 + Eop 1 2 + Eop 2 1 + Eop 2 3 + Eop 3 2

lemma A_apply_0 (f : H) (n : ℤ) :
    A f (n, 0) = f (n + 1, 0) + f (n - 1, 0) + f (n, 1) := by
  simp [A]

lemma A_apply_1 (f : H) (n : ℤ) :
    A f (n, 1) = f (n, 0) + f (n, 2) := by
  simp [A]

lemma A_apply_2 (f : H) (n : ℤ) :
    A f (n, 2) = f (n, 1) + f (n, 3) := by
  simp [A]

lemma A_apply_3 (f : H) (n : ℤ) :
    A f (n, 3) = f (n, 2) := by
  simp [A]

lemma fin4_eq_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k <;> simp

lemma H_add (f g : H) (v : V) : (f + g) v = f v + g v := rfl
lemma H_sub (f g : H) (v : V) : (f - g) v = f v - g v := rfl
lemma H_neg (f : H) (v : V) : (-f) v = -(f v) := rfl
lemma H_smul (c : ℂ) (f : H) (v : V) : (c • f) v = c * f v := rfl

lemma A_eq_tsum (f : H) (v : V) :
    (A f : V → ℂ) v = ∑' w : T.neighborSet v, (f : V → ℂ) w := by
  have htsum : (∑' w : T.neighborSet v, f w) = ∑ w ∈ neighborFinset v, f w := by
    rw [tsum_congr_set_coe (fun w => f w) (neighborSet_eq_finset v), tsum_fintype]
    exact Finset.sum_coe_sort (neighborFinset v) (fun w => f w)
  rw [htsum]
  rcases v with ⟨n, k⟩
  rcases fin4_eq_cases k with rfl | rfl | rfl | rfl
  · rw [A_apply_0, neighborFinset]
    have h1 : ((n - 1, (0 : Fin 4)) : V) ∉ ({(n + 1, (0 : Fin 4)), (n, 1)} : Finset V) := by
      simp; omega
    have h2 : ((n + 1, (0 : Fin 4)) : V) ≠ (n, 1) := by simp
    rw [Finset.sum_insert h1, Finset.sum_pair h2]; ring
  · rw [A_apply_1]; simp [neighborFinset]
  · rw [A_apply_2]; simp [neighborFinset]
  · rw [A_apply_3]; simp [neighborFinset]

/-! ### 5. Self-adjointness and real spectrum -/

lemma A_isSymmetric : A.IsSymmetric := by
  intro f g
  change ⟪A f, g⟫_ℂ = ⟪f, A g⟫_ℂ
  have hR : ∀ x y : H, ⟪Rop x, y⟫_ℂ = ⟪x, Lop y⟫_ℂ := by
    intro x y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    rw [← Equiv.tsum_eq shiftEquiv (fun v => ⟪x v, Lop y v⟫_ℂ)]
    refine tsum_congr fun ⟨n, k⟩ => ?_
    simp [shiftEquiv]
  have hL : ∀ x y : H, ⟪Lop x, y⟫_ℂ = ⟪x, Rop y⟫_ℂ := by
    intro x y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    rw [← Equiv.tsum_eq shiftEquiv.symm (fun v => ⟪x v, Rop y v⟫_ℂ)]
    refine tsum_congr fun ⟨n, k⟩ => ?_
    simp [shiftEquiv]
  have hE : ∀ (i j : Fin 4) (x y : H), ⟪Eop i j x, y⟫_ℂ = ⟪x, Eop j i y⟫_ℂ := by
    intro i j x y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    rw [← Equiv.tsum_eq (swapFin i j) (fun v => ⟪x v, Eop j i y v⟫_ℂ)]
    refine tsum_congr fun ⟨n, k⟩ => ?_
    simp only [Eop_apply, swapFin, Equiv.coe_fn_mk]
    by_cases hki : k = i
    · subst hki; simp
    · have hneq : Equiv.swap i j k ≠ j := by
        intro h
        have := congrArg (Equiv.swap i j) h
        simp at this
        exact hki this
      simp [hki, hneq]
  have hEZ : ⟪(Eop 0 0 ∘L Zop) f, g⟫_ℂ = ⟪f, (Eop 0 0 ∘L Zop) g⟫_ℂ := by
    change ⟪Eop 0 0 (Rop f + Lop f), g⟫_ℂ = ⟪f, Eop 0 0 (Rop g + Lop g)⟫_ℂ
    rw [hE 0 0]
    have hcomm : ∀ x : H, Eop 0 0 (Rop x) = Rop (Eop 0 0 x) ∧ Eop 0 0 (Lop x) = Lop (Eop 0 0 x) := by
      intro x; constructor <;> ext ⟨n, k⟩ <;> simp
    rw [inner_add_left, hR, hL, ← inner_add_right]
    congr 1
    rw [map_add, (hcomm g).1, (hcomm g).2]
    ext ⟨n, k⟩
    simp [add_comm]
  simp only [A, add_apply, inner_add_left, inner_add_right]
  rw [hEZ, hE 0 1, hE 1 0, hE 1 2, hE 2 1, hE 2 3, hE 3 2]
  ring

lemma A_isSelfAdjoint : IsSelfAdjoint A := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  exact A_isSymmetric

lemma spectrum_im_eq_zero {z : ℂ} (hz : z ∈ spectrum ℂ A) : z.im = 0 := by
  have h := A_isSelfAdjoint.mem_spectrum_eq_re hz
  simpa using congrArg Complex.im h

/-! ### 6. Resolvent gaps at `0` and `±√2` -/

noncomputable def B0 : H →L[ℂ] H :=
  (-Eop 0 1 + Eop 0 3) +
  (-Eop 1 0 + Eop 1 1 ∘L Zop - Eop 1 3 ∘L Zop) +
  (-Eop 2 3) +
  (Eop 3 0 - Eop 3 1 ∘L Zop - Eop 3 2 + Eop 3 3 ∘L Zop)

lemma B0_apply_0 (f : H) (n : ℤ) : B0 f (n, 0) = -f (n, 1) + f (n, 3) := by
  simp [B0]

lemma B0_apply_1 (f : H) (n : ℤ) :
    B0 f (n, 1) = -f (n, 0) + (f (n + 1, 1) + f (n - 1, 1)) - (f (n + 1, 3) + f (n - 1, 3)) := by
  simp [B0]

lemma B0_apply_2 (f : H) (n : ℤ) : B0 f (n, 2) = -f (n, 3) := by
  simp [B0]

lemma B0_apply_3 (f : H) (n : ℤ) :
    B0 f (n, 3) = f (n, 0) - (f (n + 1, 1) + f (n - 1, 1)) - f (n, 2) +
      (f (n + 1, 3) + f (n - 1, 3)) := by
  simp [B0]

lemma zero_not_mem_spectrum : (0 : ℂ) ∉ spectrum ℂ A := by
  rw [spectrum.notMem_iff]
  simp only [Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub]
  have h1 : (-A) * B0 = 1 := by
    ext f ⟨n, k⟩
    change -(A (B0 f) (n, k)) = f (n, k)
    rcases fin4_eq_cases k with rfl | rfl | rfl | rfl
    · rw [A_apply_0, B0_apply_0, B0_apply_0, B0_apply_1]; ring
    · rw [A_apply_1, B0_apply_0, B0_apply_2]; ring
    · rw [A_apply_2, B0_apply_1, B0_apply_3]; ring
    · rw [A_apply_3, B0_apply_2]; ring
  have h2 : B0 * (-A) = 1 := by
    ext f ⟨n, k⟩
    change B0 (-A f) (n, k) = f (n, k)
    rcases fin4_eq_cases k with rfl | rfl | rfl | rfl
    · simp only [B0_apply_0, H_neg, A_apply_1, A_apply_3]; ring
    · simp only [B0_apply_1, H_neg, A_apply_0, A_apply_1, A_apply_3]; ring
    · simp only [B0_apply_2, H_neg, A_apply_3]; ring
    · simp only [B0_apply_3, H_neg, A_apply_0, A_apply_1, A_apply_2, A_apply_3]; ring
  exact isUnit_iff_exists.mpr ⟨B0, h1, h2⟩

noncomputable def Bs (s : ℂ) : H →L[ℂ] H :=
  (-Eop 0 1 - s • Eop 0 2 - Eop 0 3) +
  (-Eop 1 0 - s • Eop 1 1 - (2 : ℂ) • Eop 1 2 - s • Eop 1 3 +
    Eop 1 1 ∘L Zop + s • (Eop 1 2 ∘L Zop) + Eop 1 3 ∘L Zop) +
  (-s • Eop 2 0 - (2 : ℂ) • Eop 2 1 - s • Eop 2 2 - Eop 2 3 +
    s • (Eop 2 1 ∘L Zop) + (2 : ℂ) • (Eop 2 2 ∘L Zop) + s • (Eop 2 3 ∘L Zop)) +
  (-Eop 3 0 - s • Eop 3 1 - Eop 3 2 +
    Eop 3 1 ∘L Zop + s • (Eop 3 2 ∘L Zop) + Eop 3 3 ∘L Zop)

lemma Bs_apply_0 (s : ℂ) (f : H) (n : ℤ) :
    Bs s f (n, 0) = -f (n, 1) - s * f (n, 2) - f (n, 3) := by
  simp only [Bs, add_apply, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    H_add, H_sub, H_neg, H_smul, Eop_apply, Zop_apply]
  simp [Fin.ext_iff]

lemma Bs_apply_1 (s : ℂ) (f : H) (n : ℤ) :
    Bs s f (n, 1) = -f (n, 0) - s * f (n, 1) - 2 * f (n, 2) - s * f (n, 3) +
      (f (n + 1, 1) + f (n - 1, 1)) + s * (f (n + 1, 2) + f (n - 1, 2)) +
      (f (n + 1, 3) + f (n - 1, 3)) := by
  simp only [Bs, add_apply, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    H_add, H_sub, H_neg, H_smul, Eop_apply, Zop_apply]
  simp [Fin.ext_iff]

lemma Bs_apply_2 (s : ℂ) (f : H) (n : ℤ) :
    Bs s f (n, 2) = -s * f (n, 0) - 2 * f (n, 1) - s * f (n, 2) - f (n, 3) +
      s * (f (n + 1, 1) + f (n - 1, 1)) + 2 * (f (n + 1, 2) + f (n - 1, 2)) +
      s * (f (n + 1, 3) + f (n - 1, 3)) := by
  simp only [Bs, add_apply, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    H_add, H_sub, H_neg, H_smul, Eop_apply, Zop_apply]
  simp [Fin.ext_iff]

lemma Bs_apply_3 (s : ℂ) (f : H) (n : ℤ) :
    Bs s f (n, 3) = -f (n, 0) - s * f (n, 1) - f (n, 2) +
      (f (n + 1, 1) + f (n - 1, 1)) + s * (f (n + 1, 2) + f (n - 1, 2)) +
      (f (n + 1, 3) + f (n - 1, 3)) := by
  simp only [Bs, add_apply, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    H_add, H_sub, H_neg, H_smul, Eop_apply, Zop_apply]
  simp [Fin.ext_iff]

lemma not_mem_spectrum_of_sq_eq_two (s : ℂ) (hs : s ^ 2 = 2) : s ∉ spectrum ℂ A := by
  rw [spectrum.notMem_iff]
  simp only [Algebra.algebraMap_eq_smul_one]
  have h1 : (s • (1 : H →L[ℂ] H) - A) * Bs s = 1 := by
    ext f ⟨n, k⟩
    change s * Bs s f (n, k) - A (Bs s f) (n, k) = f (n, k)
    rcases fin4_eq_cases k with rfl | rfl | rfl | rfl
    · rw [A_apply_0, Bs_apply_0, Bs_apply_0, Bs_apply_0, Bs_apply_1]
      linear_combination -f (n, 2) * hs
    · rw [A_apply_1, Bs_apply_1, Bs_apply_0, Bs_apply_2]
      linear_combination (-f (n, 1) - f (n, 3) + f (n + 1, 2) + f (n - 1, 2)) * hs
    · rw [A_apply_2, Bs_apply_2, Bs_apply_1, Bs_apply_3]
      linear_combination (-f (n, 0) - f (n, 2) + f (n + 1, 1) + f (n - 1, 1) +
        f (n + 1, 3) + f (n - 1, 3)) * hs
    · rw [A_apply_3, Bs_apply_3, Bs_apply_2]
      linear_combination (-f (n, 1) + f (n + 1, 2) + f (n - 1, 2)) * hs
  have h2 : Bs s * (s • (1 : H →L[ℂ] H) - A) = 1 := by
    ext f ⟨n, k⟩
    change Bs s (s • f - A f) (n, k) = f (n, k)
    rcases fin4_eq_cases k with rfl | rfl | rfl | rfl
    · simp only [Bs_apply_0, H_sub, H_smul, A_apply_1, A_apply_2, A_apply_3]
      linear_combination -f (n, 2) * hs
    · simp only [Bs_apply_1, H_sub, H_smul, A_apply_0, A_apply_1, A_apply_2, A_apply_3]
      linear_combination (-f (n, 1) - f (n, 3) + f (n + 1, 2) + f (n - 1, 2)) * hs
    · simp only [Bs_apply_2, H_sub, H_smul, A_apply_0, A_apply_1, A_apply_2, A_apply_3]
      linear_combination (-f (n, 0) - f (n, 2) + f (n + 1, 1) + f (n - 1, 1) +
        f (n + 1, 3) + f (n - 1, 3)) * hs
    · simp only [Bs_apply_3, H_sub, H_smul, A_apply_0, A_apply_1, A_apply_2, A_apply_3]
      linear_combination (-f (n, 1) + f (n + 1, 2) + f (n - 1, 2)) * hs
  exact isUnit_iff_exists.mpr ⟨Bs s, h1, h2⟩

/-! ### 7. Weyl sequences for roots of `(μ - 2)(μ³ - 2μ) - (μ² - 1) = 0` -/

def charPoly (μ : ℝ) : ℝ := (μ - 2) * (μ ^ 3 - 2 * μ) - (μ ^ 2 - 1)

def eigVec (μ : ℝ) : Fin 4 → ℂ
  | ⟨0, _⟩ => ((μ ^ 3 - 2 * μ : ℝ) : ℂ)
  | ⟨1, _⟩ => ((μ ^ 2 - 1 : ℝ) : ℂ)
  | ⟨2, _⟩ => (μ : ℂ)
  | ⟨3, _⟩ => 1

noncomputable def weylVec (μ : ℝ) (N : ℕ) : H :=
  ⟨fun v => if 0 ≤ v.1 ∧ v.1 < (N : ℤ) then eigVec μ v.2 else 0, by
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    refine summable_of_ne_finset_zero (s := Finset.Ico (0 : ℤ) (N : ℤ) ×ˢ Finset.univ) fun v hv => ?_
    simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_univ, and_true] at hv
    simp [hv]⟩

lemma weylVec_apply (μ : ℝ) (N : ℕ) (n : ℤ) (k : Fin 4) :
    weylVec μ N (n, k) = if 0 ≤ n ∧ n < (N : ℤ) then eigVec μ k else 0 := rfl

lemma mem_spectrum_of_charPoly_eq_zero {μ : ℝ} (hμ : charPoly μ = 0) :
    (μ : ℂ) ∈ spectrum ℂ A := by
  by_contra hnot
  rw [spectrum.notMem_iff] at hnot
  simp only [Algebra.algebraMap_eq_smul_one] at hnot
  obtain ⟨B, -, hBA⟩ := isUnit_iff_exists.mp hnot
  let C : ℝ := ‖B‖ * (2 * |μ ^ 3 - 2 * μ|)
  obtain ⟨N, hN2, hNC⟩ : ∃ N : ℕ, 2 ≤ N ∧ C ^ 2 < (N : ℝ) := by
    refine ⟨max 2 (Nat.floor (C ^ 2) + 1), le_max_left _ _, ?_⟩
    exact lt_of_lt_of_le (Nat.lt_floor_add_one (C ^ 2)) (by exact_mod_cast le_max_right 2 _)
  let ψ := weylVec μ N
  let Tμ : H →L[ℂ] H := (μ : ℂ) • (1 : H →L[ℂ] H) - A
  have hTμ_apply : ∀ v : V, Tμ ψ v = (μ : ℂ) * ψ v - A ψ v := fun _ => rfl
  have hpoly : ((μ : ℂ) - 2) * ((μ : ℂ) ^ 3 - 2 * (μ : ℂ)) - ((μ : ℂ) ^ 2 - 1) = 0 := by
    exact_mod_cast hμ
  have hψ_ge : (N : ℝ) ≤ ‖ψ‖ ^ 2 := by
    rw [lp_two_norm_sq]
    let emb : ℤ ↪ V := ⟨fun n => (n, (3 : Fin 4)), fun _ _ h => congrArg Prod.fst h⟩
    let S : Finset V := (Finset.Ico (0 : ℤ) (N : ℤ)).map emb
    have hsum_le : ∑ v ∈ S, ‖ψ v‖ ^ 2 ≤ ∑' v : V, ‖ψ v‖ ^ 2 :=
      Summable.sum_le_tsum S (fun _ _ => by positivity) (lp_two_summable ψ)
    have hsum_eq : ∑ v ∈ S, ‖ψ v‖ ^ 2 = (N : ℝ) := by
      rw [Finset.sum_map]
      have hterm : ∀ n ∈ Finset.Ico (0 : ℤ) (N : ℤ), ‖ψ (emb n)‖ ^ 2 = 1 := by
        intro n hn
        simp only [Finset.mem_Ico] at hn
        change ‖weylVec μ N (n, 3)‖ ^ 2 = 1
        simp [weylVec_apply, eigVec, hn.1, hn.2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Int.card_Ico]
      simp
    linarith
  have hTψ_le : ‖Tμ ψ‖ ^ 2 ≤ 4 * (μ ^ 3 - 2 * μ) ^ 2 := by
    rw [lp_two_norm_sq]
    let Bset : Finset V := {((-1 : ℤ), 0), (0, 0), ((N : ℤ) - 1, 0), ((N : ℤ), 0)}
    have hzero : ∀ v : V, v ∉ Bset → ‖Tμ ψ v‖ ^ 2 = 0 := by
      intro ⟨n, k⟩ hv
      simp only [Bset, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      have hval : Tμ ψ (n, k) = 0 := by
        rw [hTμ_apply]
        rcases fin4_eq_cases k with rfl | rfl | rfl | rfl
        · rw [A_apply_0]
          have h1 : n ≠ -1 := fun h => hv.1 (by simp [h])
          have h2 : n ≠ 0 := fun h => hv.2.1 (by simp [h])
          have h3 : n ≠ (N : ℤ) - 1 := fun h => hv.2.2.1 (by simp [h])
          have h4 : n ≠ (N : ℤ) := fun h => hv.2.2.2 (by simp [h])
          by_cases hlt : n < -1
          · simp only [ψ, weylVec_apply, show ¬(0 ≤ n ∧ n < (N : ℤ)) by omega,
              show ¬(0 ≤ n + 1 ∧ n + 1 < (N : ℤ)) by omega,
              show ¬(0 ≤ n - 1 ∧ n - 1 < (N : ℤ)) by omega, ↓reduceIte]; ring
          · by_cases hgt : (N : ℤ) < n
            · simp only [ψ, weylVec_apply, show ¬(0 ≤ n ∧ n < (N : ℤ)) by omega,
                show ¬(0 ≤ n + 1 ∧ n + 1 < (N : ℤ)) by omega,
                show ¬(0 ≤ n - 1 ∧ n - 1 < (N : ℤ)) by omega, ↓reduceIte]; ring
            · simp only [ψ, weylVec_apply, show 0 ≤ n ∧ n < (N : ℤ) by omega,
                show 0 ≤ n + 1 ∧ n + 1 < (N : ℤ) by omega,
                show 0 ≤ n - 1 ∧ n - 1 < (N : ℤ) by omega, and_self, ↓reduceIte, eigVec]
              push_cast
              linear_combination hpoly
        · rw [A_apply_1]; simp only [ψ, weylVec_apply, eigVec]; split_ifs <;> push_cast <;> ring
        · rw [A_apply_2]; simp only [ψ, weylVec_apply, eigVec]; split_ifs <;> push_cast <;> ring
        · rw [A_apply_3]; simp only [ψ, weylVec_apply, eigVec]; split_ifs <;> ring
      simp [hval]
    rw [tsum_eq_sum hzero]
    have hpt : ∀ v ∈ Bset, ‖Tμ ψ v‖ ^ 2 ≤ (μ ^ 3 - 2 * μ) ^ 2 := by
      intro v hv
      simp only [Bset, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · have hval : Tμ ψ (-1, 0) = -((μ ^ 3 - 2 * μ : ℝ) : ℂ) := by
          rw [hTμ_apply, A_apply_0]
          simp only [ψ, weylVec_apply, show ¬(0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < (N : ℤ)) by omega,
            show 0 ≤ (-1 : ℤ) + 1 ∧ (-1 : ℤ) + 1 < (N : ℤ) by omega,
            show ¬(0 ≤ (-1 : ℤ) - 1 ∧ (-1 : ℤ) - 1 < (N : ℤ)) by omega,
            and_self, ↓reduceIte, eigVec]
          ring
        rw [hval, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · have hval : Tμ ψ (0, 0) = ((μ ^ 3 - 2 * μ : ℝ) : ℂ) := by
          rw [hTμ_apply, A_apply_0]
          simp only [ψ, weylVec_apply, show 0 ≤ (0 : ℤ) ∧ (0 : ℤ) < (N : ℤ) by omega,
            show 0 ≤ (0 : ℤ) + 1 ∧ (0 : ℤ) + 1 < (N : ℤ) by omega,
            show ¬(0 ≤ (0 : ℤ) - 1 ∧ (0 : ℤ) - 1 < (N : ℤ)) by omega,
            and_self, ↓reduceIte, eigVec]
          push_cast
          linear_combination hpoly
        rw [hval, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · have hval : Tμ ψ ((N : ℤ) - 1, 0) = ((μ ^ 3 - 2 * μ : ℝ) : ℂ) := by
          rw [hTμ_apply, A_apply_0]
          simp only [ψ, weylVec_apply,
            show 0 ≤ (N : ℤ) - 1 ∧ (N : ℤ) - 1 < (N : ℤ) by omega,
            show ¬(0 ≤ (N : ℤ) - 1 + 1 ∧ (N : ℤ) - 1 + 1 < (N : ℤ)) by omega,
            show 0 ≤ (N : ℤ) - 1 - 1 ∧ (N : ℤ) - 1 - 1 < (N : ℤ) by omega,
            and_self, ↓reduceIte, eigVec]
          push_cast
          linear_combination hpoly
        rw [hval, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · have hval : Tμ ψ ((N : ℤ), 0) = -((μ ^ 3 - 2 * μ : ℝ) : ℂ) := by
          rw [hTμ_apply, A_apply_0]
          simp only [ψ, weylVec_apply,
            show ¬(0 ≤ (N : ℤ) ∧ (N : ℤ) < (N : ℤ)) by omega,
            show ¬(0 ≤ (N : ℤ) + 1 ∧ (N : ℤ) + 1 < (N : ℤ)) by omega,
            show 0 ≤ (N : ℤ) - 1 ∧ (N : ℤ) - 1 < (N : ℤ) by omega,
            and_self, ↓reduceIte, eigVec]
          ring
        rw [hval, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    calc
      ∑ v ∈ Bset, ‖Tμ ψ v‖ ^ 2
          ≤ ∑ _v ∈ Bset, (μ ^ 3 - 2 * μ) ^ 2 := Finset.sum_le_sum hpt
      _ = (Bset.card : ℝ) * (μ ^ 3 - 2 * μ) ^ 2 := by simp
      _ ≤ 4 * (μ ^ 3 - 2 * μ) ^ 2 := by
        have hcard : (Bset.card : ℝ) ≤ 4 := by
          exact_mod_cast le_trans (Finset.card_insert_le _ _)
            (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
              (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))))
        nlinarith [sq_nonneg (μ ^ 3 - 2 * μ)]
  have hnorm_Tψ : ‖Tμ ψ‖ ≤ 2 * |μ ^ 3 - 2 * μ| := by
    have hsq : ‖Tμ ψ‖ ^ 2 ≤ (2 * |μ ^ 3 - 2 * μ|) ^ 2 := by
      calc ‖Tμ ψ‖ ^ 2 ≤ 4 * (μ ^ 3 - 2 * μ) ^ 2 := hTψ_le
      _ = (2 * |μ ^ 3 - 2 * μ|) ^ 2 := by rw [mul_pow, sq_abs]; ring
    nlinarith [norm_nonneg (Tμ ψ), abs_nonneg (μ ^ 3 - 2 * μ)]
  have hψ_le : ‖ψ‖ ≤ C := by
    have heq : B (Tμ ψ) = ψ := by
      have := congrArg (fun L : H →L[ℂ] H => L ψ) hBA
      simpa [Tμ] using this
    calc ‖ψ‖ = ‖B (Tμ ψ)‖ := by rw [heq]
    _ ≤ ‖B‖ * ‖Tμ ψ‖ := B.le_opNorm (Tμ ψ)
    _ ≤ ‖B‖ * (2 * |μ ^ 3 - 2 * μ|) :=
      mul_le_mul_of_nonneg_left hnorm_Tψ (norm_nonneg B)
  have hψ_sq_le : ‖ψ‖ ^ 2 ≤ C ^ 2 := by
    nlinarith [norm_nonneg ψ, show 0 ≤ C by positivity]
  linarith

/-! ### 8. Four roots and four distinct connected components -/

lemma exists_root_in (a b : ℝ) (hab : a < b) (hsign : charPoly a * charPoly b < 0) :
    ∃ μ ∈ Set.Ioo a b, charPoly μ = 0 := by
  have hcont : ContinuousOn charPoly (Set.Icc a b) := by
    unfold charPoly; fun_prop
  by_cases ha : charPoly a < 0
  · have hb : 0 < charPoly b := by nlinarith
    obtain ⟨μ, hμ_mem, hμ0⟩ := intermediate_value_Icc hab.le hcont ⟨ha.le, hb.le⟩
    refine ⟨μ, ⟨?_, ?_⟩, hμ0⟩
    · exact lt_of_le_of_ne hμ_mem.1 (fun h => by subst h; linarith)
    · exact lt_of_le_of_ne hμ_mem.2 (fun h => by subst h; linarith)
  · have ha' : 0 < charPoly a := by
      rcases lt_or_eq_of_le (not_lt.mp ha) with h | h
      · exact h
      · simp [← h] at hsign
    have hb : charPoly b < 0 := by nlinarith
    obtain ⟨μ, hμ_mem, hμ0⟩ := intermediate_value_Icc' hab.le hcont ⟨hb.le, ha'.le⟩
    refine ⟨μ, ⟨?_, ?_⟩, hμ0⟩
    · exact lt_of_le_of_ne hμ_mem.1 (fun h => by subst h; linarith)
    · exact lt_of_le_of_ne hμ_mem.2 (fun h => by subst h; linarith)

lemma connectedComponent_ne_of_gap {x y : ↥(spectrum ℂ A)} {c : ℝ}
    (hx : x.1.re < c) (hy : c < y.1.re) (hc : (c : ℂ) ∉ spectrum ℂ A) :
    ConnectedComponents.mk x ≠ ConnectedComponents.mk y := by
  intro heq
  have hceq : connectedComponent x = connectedComponent y := by
    simpa [ConnectedComponents.coe_eq_coe] using heq
  have hmem : y ∈ connectedComponent x := hceq.symm ▸ mem_connectedComponent
  have hconn : IsPreconnected ((fun z : ↥(spectrum ℂ A) => z.1.re) '' connectedComponent x) :=
    isConnected_connectedComponent.isPreconnected.image _
      (Complex.continuous_re.comp continuous_subtype_val).continuousOn
  have hIcc : Set.Icc x.1.re y.1.re ⊆
      (fun z : ↥(spectrum ℂ A) => z.1.re) '' connectedComponent x :=
    hconn.Icc_subset ⟨x, mem_connectedComponent, rfl⟩ ⟨y, hmem, rfl⟩
  obtain ⟨z, -, hz_re⟩ := hIcc ⟨hx.le, hy.le⟩
  have hz_eq : z.1 = (c : ℂ) := by
    apply Complex.ext
    · simpa using hz_re
    · simpa using spectrum_im_eq_zero z.2
  exact hc (hz_eq ▸ z.2)

lemma more_than_three_components :
    3 < ENat.card (ConnectedComponents ↥(spectrum ℂ A)) := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_lt : Real.sqrt 2 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp_m3 : charPoly (-3) = 97 := by norm_num [charPoly]
  have hp_ms2 : charPoly (-Real.sqrt 2) = -1 := by
    unfold charPoly; nlinarith [hsq2]
  have hp_0 : charPoly 0 = 1 := by norm_num [charPoly]
  have hp_s2 : charPoly (Real.sqrt 2) = -1 := by
    unfold charPoly; nlinarith [hsq2]
  have hp_3 : charPoly 3 = 13 := by norm_num [charPoly]
  obtain ⟨μ0, hμ0_mem, hμ0⟩ := exists_root_in (-3) (-Real.sqrt 2) (by linarith) (by rw [hp_m3, hp_ms2]; norm_num)
  obtain ⟨μ1, hμ1_mem, hμ1⟩ := exists_root_in (-Real.sqrt 2) 0 (by linarith) (by rw [hp_ms2, hp_0]; norm_num)
  obtain ⟨μ2, hμ2_mem, hμ2⟩ := exists_root_in 0 (Real.sqrt 2) (by linarith) (by rw [hp_0, hp_s2]; norm_num)
  obtain ⟨μ3, hμ3_mem, hμ3⟩ := exists_root_in (Real.sqrt 2) 3 (by linarith) (by rw [hp_s2, hp_3]; norm_num)
  have hgap_ms2 : ((-Real.sqrt 2 : ℝ) : ℂ) ∉ spectrum ℂ A := by
    apply not_mem_spectrum_of_sq_eq_two
    push_cast
    exact_mod_cast (by nlinarith [hsq2] : (-Real.sqrt 2) ^ 2 = 2)
  have hgap_0 : ((0 : ℝ) : ℂ) ∉ spectrum ℂ A := by
    simpa using zero_not_mem_spectrum
  have hgap_s2 : ((Real.sqrt 2 : ℝ) : ℂ) ∉ spectrum ℂ A := by
    apply not_mem_spectrum_of_sq_eq_two
    exact_mod_cast hsq2
  let x : Fin 4 → ↥(spectrum ℂ A) := fun i =>
    match i with
    | ⟨0, _⟩ => ⟨(μ0 : ℂ), mem_spectrum_of_charPoly_eq_zero hμ0⟩
    | ⟨1, _⟩ => ⟨(μ1 : ℂ), mem_spectrum_of_charPoly_eq_zero hμ1⟩
    | ⟨2, _⟩ => ⟨(μ2 : ℂ), mem_spectrum_of_charPoly_eq_zero hμ2⟩
    | ⟨3, _⟩ => ⟨(μ3 : ℂ), mem_spectrum_of_charPoly_eq_zero hμ3⟩
  have hlt_ne : ∀ i j : Fin 4, i < j → ConnectedComponents.mk (x i) ≠ ConnectedComponents.mk (x j) := by
    intro i j hlt
    fin_cases i <;> fin_cases j <;> simp at hlt
    · exact connectedComponent_ne_of_gap (by simpa [x] using hμ0_mem.2)
        (by simpa [x] using hμ1_mem.1) hgap_ms2
    · exact connectedComponent_ne_of_gap (by simpa [x] using hμ0_mem.2)
        (by simpa [x] using lt_trans (by linarith : -Real.sqrt 2 < 0) hμ2_mem.1) hgap_ms2
    · exact connectedComponent_ne_of_gap (by simpa [x] using hμ0_mem.2)
        (by simpa [x] using lt_trans (by linarith : -Real.sqrt 2 < Real.sqrt 2) hμ3_mem.1) hgap_ms2
    · exact connectedComponent_ne_of_gap (by simpa [x] using hμ1_mem.2)
        (by simpa [x] using hμ2_mem.1) hgap_0
    · exact connectedComponent_ne_of_gap (by simpa [x] using hμ1_mem.2)
        (by simpa [x] using lt_trans hs2_pos hμ3_mem.1) hgap_0
    · exact connectedComponent_ne_of_gap (by simpa [x] using hμ2_mem.2)
        (by simpa [x] using hμ3_mem.1) hgap_s2
  have hinj : Function.Injective (fun i : Fin 4 => ConnectedComponents.mk (x i)) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt_ne i j h hij
    · exact hlt_ne j i h hij.symm
  have hle : (4 : ENat) ≤ ENat.card (ConnectedComponents ↥(spectrum ℂ A)) := by
    have h4 : ENat.card (Fin 4) = 4 := by simp [ENat.card_eq_coe_fintype_card]
    simpa [h4] using ENat.card_le_card_of_injective hinj
  exact lt_of_lt_of_le (by decide : (3 : ENat) < 4) hle

end OMA.Aux_mo_347447

theorem OMA.solution : type_of% @OMA.S_mo_347447.main := by
  refine ⟨OMA.Aux_mo_347447.V, inferInstance, OMA.Aux_mo_347447.T, OMA.Aux_mo_347447.A,
    OMA.Aux_mo_347447.T_isTree, OMA.Aux_mo_347447.finite_orbits,
    OMA.Aux_mo_347447.neighborSet_finite, OMA.Aux_mo_347447.A_eq_tsum,
    OMA.Aux_mo_347447.more_than_three_components⟩
