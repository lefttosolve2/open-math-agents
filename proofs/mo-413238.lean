import OMAStatements.S_mo_413238

-- Problem: Generate graphs of n nodes with 4 edges at each node
-- Upstream: formal-conjectures statements/mo-413238.lean:0 (declaration OMA.S_mo_413238.main)
-- Credit: @mt211211 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof outline.
* (A) `fixedCount σ` counts the 4-regular multiplicity functions fixed by `σ`: `edgeCycles σ`
  partitions the edges into `⟨σ⟩`-orbits, an invariant multigraph is constant on each orbit, and
  the coefficient of the product of `cyclePolynomial`s counts the orbit values with all degrees 4.
* (B) Burnside, by double counting: the sum over `σ` is `n!` times the number of orbits.
* (C) An orbit is determined by the multiset of isomorphism types of its connected components
  (gluing component isomorphisms with `Equiv.ofFiberEquiv` and `Equiv.sigmaCongr`), and every
  multiset of connected types with total size `n` occurs (disjoint sums). Counting such multisets
  gives the coefficient of `x^n` in the product over `1 ≤ j ≤ n`; the factor `j = n` contributes
  `connectedCount n`, the others form `smallerComponents connectedCount n`.
-/

section PartBasic

open Equiv Finset

namespace M413

/-! ## Multigraphs on an arbitrary finite vertex type -/

section General

variable {V W X : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype X] [DecidableEq X]

abbrev Gr (V : Type*) := Sym2 V → Fin 5

/-- `Sym2.map` along an equivalence, as an equivalence. -/
def symE (e : V ≃ W) : Sym2 V ≃ Sym2 W where
  toFun := Sym2.map e
  invFun := Sym2.map e.symm
  left_inv x := by rw [Sym2.map_map]; simp
  right_inv x := by rw [Sym2.map_map]; simp

@[simp] theorem symE_apply (e : V ≃ W) (x : Sym2 V) : symE e x = Sym2.map e x := rfl
@[simp] theorem symE_symm_apply (e : V ≃ W) (x : Sym2 W) : (symE e).symm x = Sym2.map e.symm x :=
  rfl

noncomputable def inc (v : V) (e : Sym2 V) : ℕ := by
  classical
  exact if e = s(v, v) then 2 else if v ∈ e then 1 else 0

noncomputable def deg (m : Gr V) (v : V) : ℕ :=
  ∑ e : Sym2 V, (m e : ℕ) * inc v e

def Reg (m : Gr V) : Prop := ∀ v, deg m v = 4

def adj (m : Gr V) (i j : V) : Prop := i ≠ j ∧ 0 < (m s(i, j) : ℕ)

def Conn (m : Gr V) : Prop := ∀ u v, Relation.ReflTransGen (adj m) u v

/-- Transport of a multigraph along a bijection of vertices. -/
def tr (e : V ≃ W) (m : Gr V) : Gr W := fun x => m (Sym2.map e.symm x)

theorem tr_apply (e : V ≃ W) (m : Gr V) (x : Sym2 W) : tr e m x = m (Sym2.map e.symm x) := rfl

theorem tr_mk (e : V ≃ W) (m : Gr V) (a b : W) : tr e m s(a, b) = m s(e.symm a, e.symm b) := rfl

theorem tr_refl (m : Gr V) : tr (Equiv.refl V) m = m := by
  funext x; simp [tr, Sym2.map_id']

theorem tr_trans (e : V ≃ W) (f : W ≃ X) (m : Gr V) : tr (e.trans f) m = tr f (tr e m) := by
  funext x; simp only [tr, Sym2.map_map]; rfl

theorem tr_symm_tr (e : V ≃ W) (m : Gr V) : tr e.symm (tr e m) = m := by
  rw [← tr_trans]; simp [tr_refl]

theorem inc_map (e : V ≃ W) (v : V) (x : Sym2 V) : inc (e v) (Sym2.map e x) = inc v x := by
  have h1 : (Sym2.map e x = s(e v, e v)) ↔ x = s(v, v) := by
    rw [show s(e v, e v) = Sym2.map e s(v, v) by simp]
    exact (Sym2.map.injective e.injective).eq_iff
  have h2 : e v ∈ Sym2.map e x ↔ v ∈ x := by
    rw [Sym2.mem_map]
    constructor
    · rintro ⟨a, ha, hav⟩; rwa [e.injective hav] at ha
    · intro h; exact ⟨v, h, rfl⟩
  unfold inc
  simp only [h1, h2]

theorem deg_tr (e : V ≃ W) (m : Gr V) (w : W) : deg (tr e m) w = deg m (e.symm w) := by
  unfold deg
  symm
  refine Fintype.sum_equiv (symE e) _ _ fun x => ?_
  simp only [symE_apply, tr_apply, Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id', id]
  congr 1
  conv_rhs => rw [show w = e (e.symm w) by simp]
  rw [inc_map]

theorem reg_tr (e : V ≃ W) {m : Gr V} (h : Reg m) : Reg (tr e m) := fun w => by
  rw [deg_tr]; exact h _

theorem adj_tr (e : V ≃ W) (m : Gr V) (a b : V) : adj (tr e m) (e a) (e b) ↔ adj m a b := by
  simp [adj, tr_mk]

theorem conn_tr (e : V ≃ W) {m : Gr V} (h : Conn m) : Conn (tr e m) := by
  intro u v
  have key : ∀ a b : V, Relation.ReflTransGen (adj m) a b →
      Relation.ReflTransGen (adj (tr e m)) (e a) (e b) := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail ((adj_tr e m _ _).mpr hbc)
  simpa using key (e.symm u) (e.symm v) (h _ _)

/-- Two multigraphs are isomorphic. -/
def Iso (m : Gr V) (m' : Gr W) : Prop := ∃ e : V ≃ W, tr e m = m'

theorem Iso.symm {m : Gr V} {m' : Gr W} (h : Iso m m') : Iso m' m := by
  obtain ⟨e, rfl⟩ := h; exact ⟨e.symm, tr_symm_tr e m⟩

theorem Iso.trans {m : Gr V} {m' : Gr W} {m'' : Gr X} (h : Iso m m') (h' : Iso m' m'') :
    Iso m m'' := by
  obtain ⟨e, rfl⟩ := h; obtain ⟨f, rfl⟩ := h'; exact ⟨e.trans f, tr_trans e f m⟩

theorem Iso.refl (m : Gr V) : Iso m m := ⟨Equiv.refl V, tr_refl m⟩

end General

/-! ## Burnside, by double counting -/

section Burnside

variable {Γ X : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ] [DecidableEq X]
  (act : Γ → X → X) (act_one : ∀ x, act 1 x = x) (act_mul : ∀ g h x, act (g * h) x = act g (act h x))

def orbF (x : X) : Finset X := univ.image fun g => act g x

include act_one act_mul in
theorem mem_orbF_iff {x y : X} : y ∈ orbF act x ↔ orbF act y = orbF act x := by
  constructor
  · intro hy
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hy
    ext z
    simp only [orbF, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨h * g, act_mul _ _ _⟩
    · rintro ⟨h, rfl⟩; exact ⟨h * g⁻¹, by rw [act_mul, ← act_mul g⁻¹, inv_mul_cancel, act_one]⟩
  · intro h; rw [← h]; exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, act_one y⟩

include act_one act_mul in
theorem stab_mul_orb (x : X) :
    #(univ.filter fun g : Γ => act g x = x) * #(orbF act x) = Fintype.card Γ := by
  classical
  rw [← Finset.card_univ, Finset.card_eq_sum_card_image (fun g => act g x) univ, mul_comm]
  rw [← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨g0, -, rfl⟩ := Finset.mem_image.mp hy
  symm
  refine Finset.card_bij (fun g _ => g0⁻¹ * g) ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rw [act_mul, hg, ← act_mul, inv_mul_cancel, act_one]
  · intro a _ b _ h; simpa using h
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    refine ⟨g0 * h, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [act_mul, hh]

include act_one act_mul in
theorem burnside (R : Finset X) (hR : ∀ g, ∀ x ∈ R, act g x ∈ R) :
    ∑ g : Γ, #(R.filter fun x => act g x = x) = Fintype.card Γ * #(R.image (orbF act)) := by
  classical
  have h1 : ∑ g : Γ, #(R.filter fun x => act g x = x) =
      ∑ x ∈ R, #(univ.filter fun g : Γ => act g x = x) := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [h1, ← Finset.sum_image' (f := fun _ => Fintype.card Γ) (g := orbF act)
    (fun x => #(univ.filter fun g : Γ => act g x = x)) ?_]
  · rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro x hx
    symm
    have hsub : R.filter (fun y => orbF act y = orbF act x) = orbF act x := by
      ext y
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨-, h⟩; exact (mem_orbF_iff act act_one act_mul).mpr h
      · intro hy
        refine ⟨?_, (mem_orbF_iff act act_one act_mul).mp hy⟩
        obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hy
        exact hR g x hx
    have hstab : ∀ y ∈ R.filter (fun y => orbF act y = orbF act x),
        #(univ.filter fun g : Γ => act g y = y) * #(orbF act x) = Fintype.card Γ := by
      intro y hy
      rw [← (Finset.mem_filter.mp hy).2]
      exact stab_mul_orb act act_one act_mul y
    have hpos : 0 < #(orbF act x) :=
      Finset.card_pos.mpr ⟨x, (mem_orbF_iff act act_one act_mul).mpr rfl⟩
    calc ∑ y ∈ R.filter (fun y => orbF act y = orbF act x), #(univ.filter fun g : Γ => act g y = y)
        = ∑ y ∈ R.filter (fun y => orbF act y = orbF act x), Fintype.card Γ / #(orbF act x) :=
          Finset.sum_congr rfl fun y hy => by
            rw [← hstab y hy, Nat.mul_div_cancel _ hpos]
      _ = Fintype.card Γ := by
          rw [Finset.sum_const, hsub, smul_eq_mul]
          have := hstab x (by simp [hx])
          rw [← this, Nat.mul_div_cancel _ hpos, mul_comm]

end Burnside

end M413

end PartBasic

section PartFixed

open Equiv Finset
open OMA.S_mo_413238

namespace M413

noncomputable section

instance instDecReg {V : Type*} [Fintype V] [DecidableEq V] (m : Gr V) : Decidable (Reg m) := by
  unfold Reg; infer_instance

variable {n : ℕ}

theorem incidence_eq (v : Fin n) (e : Edge n) : incidence v e = inc v e := rfl
theorem degree_eq (m : Multiplicity n) (v : Fin n) : degree m v = deg m v := rfl

section Orbits
variable (σ : Perm (Fin n))

def O (e : Edge n) : Finset (Edge n) :=
  (Finset.range (orderOf σ)).image fun j => Sym2.map ⇑(σ ^ j) e

theorem mem_O {e y : Edge n} : y ∈ O σ e ↔ ∃ k : ℤ, Sym2.map ⇑(σ ^ k) e = y := by
  unfold O
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j, -, rfl⟩; exact ⟨j, by rw [zpow_natCast]⟩
  · rintro ⟨k, rfl⟩
    have hpos : (0 : ℤ) < orderOf σ := by exact_mod_cast orderOf_pos σ
    have h1 := Int.emod_lt_of_pos k hpos
    have h2 := Int.emod_nonneg k hpos.ne'
    refine ⟨(k % (orderOf σ : ℤ)).toNat, ?_, ?_⟩
    · rw [Finset.mem_range]; omega
    · rw [← zpow_natCast, Int.toNat_of_nonneg h2, zpow_mod_orderOf]

theorem self_mem_O (e : Edge n) : e ∈ O σ e := (mem_O σ).mpr ⟨0, by simp⟩

theorem O_eq_of_mem {e y : Edge n} (h : y ∈ O σ e) : O σ y = O σ e := by
  obtain ⟨k0, rfl⟩ := (mem_O σ).mp h
  ext z
  rw [mem_O, mem_O]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k + k0, by rw [Sym2.map_map, zpow_add, Perm.coe_mul]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k - k0, by rw [Sym2.map_map, ← Perm.coe_mul, ← zpow_add, sub_add_cancel]⟩

theorem edgeCycles_eq : edgeCycles σ = univ.image (O σ) := rfl

theorem O_mem (e : Edge n) : O σ e ∈ edgeCycles σ := by
  rw [edgeCycles_eq]; exact Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩

theorem eq_O_of_mem {A : Finset (Edge n)} (hA : A ∈ edgeCycles σ) {e : Edge n} (he : e ∈ A) :
    A = O σ e := by
  rw [edgeCycles_eq] at hA
  obtain ⟨e0, -, rfl⟩ := Finset.mem_image.mp hA
  exact (O_eq_of_mem σ he).symm

theorem inv_zpow {m : Multiplicity n} (hm : tr σ m = m) :
    ∀ (k : ℤ) (e : Edge n), m (Sym2.map ⇑(σ ^ k) e) = m e := by
  have h1 : ∀ e, m (Sym2.map ⇑σ.symm e) = m e := fun e => congrFun hm e
  have h2 : ∀ e, m (Sym2.map ⇑σ e) = m e := by
    intro e
    have := h1 (Sym2.map ⇑σ e)
    simp only [Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id, Sym2.map_id', id_eq] at this
    exact this.symm
  intro k
  induction k using Int.induction_on with
  | zero => intro e; simp
  | succ i ih =>
    intro e
    rw [zpow_add_one, Perm.coe_mul, ← Sym2.map_map, ih, h2]
  | pred i ih =>
    intro e
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Perm.coe_mul, ← Sym2.map_map, ih, Perm.inv_def,
      h1]

theorem O_map_symm (e : Edge n) : O σ (Sym2.map ⇑σ.symm e) = O σ e :=
  O_eq_of_mem σ ((mem_O σ).mpr ⟨-1, by rw [zpow_neg_one, Perm.inv_def]⟩)

/-- A multiplicity that is constant on the edge orbits. -/
def Phi (p : edgeCycles σ → Fin 5) : Multiplicity n := fun e => p ⟨O σ e, O_mem σ e⟩

theorem deg_Phi (p : edgeCycles σ → Fin 5) (v : Fin n) :
    deg (Phi σ p) v = ∑ A : edgeCycles σ, (p A : ℕ) * ∑ e ∈ (A : Finset (Edge n)), inc v e := by
  unfold deg
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ)
    (g := fun e => (⟨O σ e, O_mem σ e⟩ : edgeCycles σ)) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.mul_sum]
  have hfib : (univ.filter fun e : Edge n => (⟨O σ e, O_mem σ e⟩ : edgeCycles σ) = A) =
      (A : Finset (Edge n)) := by
    ext e
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro rfl; exact self_mem_O σ e
    · intro he; exact Subtype.ext (eq_O_of_mem σ A.2 he).symm
  rw [hfib]
  refine Finset.sum_congr rfl fun e he => ?_
  have : (⟨O σ e, O_mem σ e⟩ : edgeCycles σ) = A := Subtype.ext (eq_O_of_mem σ A.2 he).symm
  simp only [Phi, this]

theorem tr_Phi (p : edgeCycles σ → Fin 5) : tr σ (Phi σ p) = Phi σ p := by
  funext e
  simp only [tr, Phi, O_map_symm]

theorem Phi_injective : Function.Injective (Phi σ) := by
  intro p q h
  funext A
  have hA : (A : Finset (Edge n)) ∈ univ.image (O σ) := A.2
  obtain ⟨e, -, he⟩ := Finset.mem_image.mp hA
  have := congrFun h e
  simp only [Phi] at this
  have hA' : (⟨O σ e, O_mem σ e⟩ : edgeCycles σ) = A := Subtype.ext he
  rwa [hA'] at this

theorem exists_Phi {m : Multiplicity n} (hm : tr σ m = m) : ∃ p, Phi σ p = m := by
  have hne : ∀ A : edgeCycles σ, (A : Finset (Edge n)).Nonempty := by
    intro A
    have hA : (A : Finset (Edge n)) ∈ univ.image (O σ) := A.2
    obtain ⟨e, -, he⟩ := Finset.mem_image.mp hA
    exact ⟨e, he ▸ self_mem_O σ e⟩
  refine ⟨fun A => m (hne A).choose, ?_⟩
  funext e
  simp only [Phi]
  have hmem := (hne ⟨O σ e, O_mem σ e⟩).choose_spec
  obtain ⟨k, hk⟩ := (mem_O σ).mp hmem
  rw [← hk, inv_zpow σ hm]

end Orbits

theorem fixedCount_formula (σ : Perm (Fin n)) :
    fixedCount σ = #(univ.filter fun p : edgeCycles σ → Fin 5 =>
      ∀ v, ∑ A : edgeCycles σ, (p A : ℕ) * ∑ e ∈ (A : Finset (Edge n)), inc v e = 4) := by
  classical
  unfold fixedCount cyclePolynomial
  rw [← Finset.prod_coe_sort]
  simp_rw [← Fin.sum_univ_eq_sum_range (fun k => (MvPolynomial.monomial
    (Finsupp.equivFunOnFinite.symm fun v => k * ∑ e ∈ _, incidence v e) (1 : ℕ)))]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp_rw [← MvPolynomial.monomial_sum_one, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_boole]
  push_cast
  congr 1
  apply Finset.filter_congr
  intro p _
  rw [DFunLike.ext_iff]
  refine forall_congr' fun v => ?_
  rw [Finsupp.finset_sum_apply]
  simp [incidence_eq]

theorem fixedCount_eq (σ : Perm (Fin n)) :
    fixedCount σ = #((univ.filter fun m : Multiplicity n => Reg m).filter fun m => tr σ m = m) := by
  rw [fixedCount_formula]
  refine Finset.card_bij (fun p _ => Phi σ p) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    refine ⟨fun v => ?_, tr_Phi σ p⟩
    rw [deg_Phi]; exact hp v
  · intro p _ q _ h; exact Phi_injective σ h
  · intro m hm
    simp only [mem_filter, mem_univ, true_and] at hm
    obtain ⟨p, rfl⟩ := exists_Phi σ hm.2
    refine ⟨p, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    intro v
    rw [← deg_Phi]; exact hm.1 v

end

end M413

end PartFixed

section PartComp

open Equiv Finset
open scoped Classical

namespace M413

noncomputable section

/-! ## Orbits on `Fin j` and the isomorphism key -/

def orbT {j : ℕ} (m : Gr (Fin j)) : Finset (Gr (Fin j)) :=
  univ.image fun σ : Perm (Fin j) => tr σ m

theorem tr_one {j : ℕ} (m : Gr (Fin j)) : tr (1 : Perm (Fin j)) m = m := tr_refl m

theorem tr_mul {j : ℕ} (σ τ : Perm (Fin j)) (m : Gr (Fin j)) :
    tr (σ * τ) m = tr σ (tr τ m) := by
  rw [Perm.mul_def, tr_trans]

theorem orbT_eq_iff {j : ℕ} {a b : Gr (Fin j)} : orbT a = orbT b ↔ Iso a b := by
  constructor
  · intro hab
    have : b ∈ orbT a := by rw [hab]; exact mem_image.mpr ⟨1, mem_univ _, tr_one b⟩
    obtain ⟨σ, -, hσ⟩ := mem_image.mp this
    exact ⟨σ, hσ⟩
  · rintro ⟨σ, hσ⟩
    have hb : b ∈ orbF (fun σ : Perm (Fin j) => tr σ) a := mem_image.mpr ⟨σ, mem_univ _, hσ⟩
    exact ((mem_orbF_iff (fun σ : Perm (Fin j) => tr σ) tr_one tr_mul).mp hb).symm

abbrev K := Σ j : ℕ, Finset (Gr (Fin j))

def key {T : Type*} [Fintype T] [DecidableEq T] (g : Gr T) : K :=
  ⟨Fintype.card T, orbT (tr (Fintype.equivFin T) g)⟩

theorem sigma_eq_iff {j k : ℕ} (h : j = k) (a : Gr (Fin j)) (b : Gr (Fin k)) :
    ((⟨j, orbT a⟩ : K) = ⟨k, orbT b⟩) ↔ Iso a b := by
  subst h
  rw [Sigma.mk.inj_iff]
  simp only [heq_eq_eq, true_and]
  exact orbT_eq_iff

theorem key_eq_iff {T U : Type*} [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]
    (g : Gr T) (g' : Gr U) : key g = key g' ↔ Iso g g' := by
  have hT : Iso g (tr (Fintype.equivFin T) g) := ⟨_, rfl⟩
  have hU : Iso g' (tr (Fintype.equivFin U) g') := ⟨_, rfl⟩
  constructor
  · intro h
    have hc : Fintype.card T = Fintype.card U := congrArg Sigma.fst h
    exact hT.trans (((sigma_eq_iff hc _ _).mp h).trans hU.symm)
  · rintro ⟨e, he⟩
    have hc : Fintype.card T = Fintype.card U := Fintype.card_congr e
    exact (sigma_eq_iff hc _ _).mpr (hT.symm.trans (⟨e, he⟩ : Iso g g') |>.trans hU)

theorem key_fin {j : ℕ} (r : Gr (Fin j)) : key r = ⟨j, orbT r⟩ :=
  (sigma_eq_iff (Fintype.card_fin j) _ _).mpr ⟨(Fintype.equivFin (Fin j)).symm, by
    rw [← tr_trans]; simp [tr_refl]⟩

/-! ## Connected components -/

section Comp

variable {V : Type*} [Fintype V] [DecidableEq V] (m : Gr V)

def Rr : V → V → Prop := Relation.ReflTransGen (adj m)

theorem adj_symm {a b : V} (h : adj m a b) : adj m b a := by
  obtain ⟨h1, h2⟩ := h; exact ⟨Ne.symm h1, by rwa [Sym2.eq_swap]⟩

theorem Rr_symm {a b : V} (h : Rr m a b) : Rr m b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (adj_symm m hbc) ih

theorem Rr_trans {a b c : V} (h1 : Rr m a b) (h2 : Rr m b c) : Rr m a c :=
  Relation.ReflTransGen.trans h1 h2

def comp (v : V) : Finset V := univ.filter (Rr m v)

theorem mem_comp {v u : V} : u ∈ comp m v ↔ Rr m v u := by simp [comp]

theorem self_mem_comp (v : V) : v ∈ comp m v := (mem_comp m).mpr Relation.ReflTransGen.refl

theorem comp_eq_iff {u v : V} : comp m u = comp m v ↔ Rr m u v := by
  constructor
  · intro h; have := self_mem_comp m v; rw [← h, mem_comp] at this; exact this
  · intro h; ext w; rw [mem_comp, mem_comp]
    exact ⟨fun h' => Rr_trans m (Rr_symm m h) h', fun h' => Rr_trans m h h'⟩

def comps : Finset (Finset V) := univ.image (comp m)

theorem comp_mem_comps (v : V) : comp m v ∈ comps m := mem_image.mpr ⟨v, mem_univ _, rfl⟩

theorem mem_iff_comp_eq {S : Finset V} (hS : S ∈ comps m) {v : V} : v ∈ S ↔ comp m v = S := by
  obtain ⟨u, -, rfl⟩ := mem_image.mp hS
  rw [mem_comp, comp_eq_iff]
  exact ⟨Rr_symm m, Rr_symm m⟩

theorem zero_of_comp_ne {a b : V} (h : comp m a ≠ comp m b) : m s(a, b) = 0 := by
  by_contra hne
  apply h
  rw [comp_eq_iff]
  refine Relation.ReflTransGen.single ⟨fun hab => h (by rw [hab]), ?_⟩
  exact Nat.pos_of_ne_zero fun h0 => hne (Fin.ext h0)

/-- Restriction to a set of vertices. -/
def res (S : Finset V) : Gr {v // v ∈ S} := fun e => m (Sym2.map Subtype.val e)

def keyS (S : Finset V) : K := key (res m S)

/-- The number of components with a given key. -/
def kc (κ : K) : ℕ := #((comps m).filter fun S => keyS m S = κ)

def cv (v : V) : comps m := ⟨comp m v, comp_mem_comps m v⟩

theorem cv_eq_of_mem {S : comps m} {v : V} (hv : v ∈ S.1) : cv m v = S :=
  Subtype.ext ((mem_iff_comp_eq m S.2).mp hv)

/-- A vertex set is the disjoint union of its components. -/
def D : (Σ S : comps m, {v // v ∈ S.1}) ≃ V where
  toFun x := x.2.1
  invFun v := ⟨cv m v, ⟨v, self_mem_comp m v⟩⟩
  left_inv := by
    rintro ⟨S, v, hv⟩
    have : cv m v = S := cv_eq_of_mem m hv
    subst this; rfl
  right_inv _ := rfl

end Comp

/-! ## Equal key counts give an isomorphism -/

section IsoOfKc

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem card_fiber (m : Gr V) (κ : K) :
    Fintype.card {S : comps m // keyS m S.1 = κ} = kc m κ := by
  rw [Fintype.card_subtype, kc, Finset.card_filter, Finset.card_filter]
  exact Finset.sum_coe_sort (comps m) (fun S => if keyS m S = κ then 1 else 0)

theorem iso_of_kc (m : Gr V) (m' : Gr W) (h : kc m = kc m') : Iso m m' := by
  let f : comps m → K := fun S => keyS m S.1
  let g : comps m' → K := fun S => keyS m' S.1
  have hcard : ∀ κ, Fintype.card {S // f S = κ} = Fintype.card {S // g S = κ} := by
    intro κ; rw [card_fiber, card_fiber, h]
  let e : ∀ κ, {S // f S = κ} ≃ {S // g S = κ} := fun κ => Fintype.equivOfCardEq (hcard κ)
  let τ : comps m ≃ comps m' := Equiv.ofFiberEquiv e
  have hτ : ∀ S, g (τ S) = f S := Equiv.ofFiberEquiv_map e
  have hiso : ∀ S : comps m, Iso (res m S.1) (res m' (τ S).1) :=
    fun S => (key_eq_iff _ _).mp (hτ S).symm
  choose ε hε using hiso
  let E : V ≃ W := (D m).symm.trans ((Equiv.sigmaCongr τ ε).trans (D m'))
  have hE : ∀ (S : comps m) (v : V) (hv : v ∈ S.1), E v = (ε S ⟨v, hv⟩).1 := by
    intro S v hv
    have : cv m v = S := cv_eq_of_mem m hv
    subst this; rfl
  have hEmem : ∀ v, E v ∈ (τ (cv m v)).1 := fun v => by
    rw [hE (cv m v) v (self_mem_comp m v)]; exact (ε _ _).2
  have key : ∀ y : Sym2 V, m' (Sym2.map E y) = m y := by
    intro y
    induction y using Sym2.ind with
    | _ a b =>
      rw [Sym2.map_mk]
      by_cases hab : comp m a = comp m b
      · set S := cv m a
        have ha : a ∈ S.1 := self_mem_comp m a
        have hb : b ∈ S.1 := by
          show b ∈ comp m a; rw [hab]; exact self_mem_comp m b
        rw [hE S a ha, hE S b hb]
        have h1 := congrFun (hε S) s(ε S ⟨a, ha⟩, ε S ⟨b, hb⟩)
        simp only [res, tr_mk, Equiv.symm_apply_apply, Sym2.map_mk] at h1
        exact h1.symm
      · rw [zero_of_comp_ne m hab]
        apply zero_of_comp_ne m'
        intro h'
        apply hab
        have h1 : cv m' (E a) = τ (cv m a) := cv_eq_of_mem m' (hEmem a)
        have h2 : cv m' (E b) = τ (cv m b) := cv_eq_of_mem m' (hEmem b)
        have h3 : cv m' (E a) = cv m' (E b) := Subtype.ext h'
        rw [h1, h2] at h3
        exact congrArg Subtype.val (τ.injective h3)
  refine ⟨E, funext fun x => ?_⟩
  rw [tr_apply, ← key]
  congr 1
  rw [Sym2.map_map]; simp

end IsoOfKc

/-! ## Key counts are invariant under transport -/

section KcTr

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem Rr_tr (E : V ≃ W) (m : Gr V) {a b : V} (h : Rr m a b) : Rr (tr E m) (E a) (E b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail ((adj_tr E m _ _).mpr hbc)

theorem Rr_tr_iff (E : V ≃ W) (m : Gr V) (a b : V) : Rr (tr E m) (E a) (E b) ↔ Rr m a b := by
  refine ⟨fun h => ?_, Rr_tr E m⟩
  have := Rr_tr E.symm (tr E m) h
  simpa [tr_symm_tr] using this

theorem comp_tr (E : V ≃ W) (m : Gr V) (v : V) :
    comp (tr E m) (E v) = (comp m v).map E.toEmbedding := by
  ext w
  rw [mem_comp, Finset.mem_map_equiv, mem_comp]
  conv_lhs => rw [show w = E (E.symm w) by simp]
  exact Rr_tr_iff E m _ _

def mapE (E : V ≃ W) : Finset V ↪ Finset W :=
  ⟨fun S => S.map E.toEmbedding, Finset.map_injective _⟩

theorem comps_tr (E : V ≃ W) (m : Gr V) : comps (tr E m) = (comps m).map (mapE E) := by
  ext T
  simp only [comps, Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and, mapE,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨comp m (E.symm w), ⟨E.symm w, rfl⟩, ?_⟩
    rw [← comp_tr]; simp
  · rintro ⟨S, ⟨v, rfl⟩, rfl⟩
    exact ⟨E v, comp_tr E m v⟩

theorem keyS_tr (E : V ≃ W) (m : Gr V) (S : Finset V) :
    keyS (tr E m) (S.map E.toEmbedding) = keyS m S := by
  symm
  apply (key_eq_iff _ _).mpr
  refine ⟨E.subtypeEquiv (fun v => by simp [Finset.mem_map_equiv]), funext fun x => ?_⟩
  induction x using Sym2.ind with
  | _ a b =>
    simp only [res, tr_mk, Sym2.map_mk]
    rfl

theorem kc_tr (E : V ≃ W) (m : Gr V) : kc (tr E m) = kc m := by
  funext κ
  unfold kc
  rw [comps_tr, Finset.filter_map, Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro S _
  simp only [Function.comp, mapE, Function.Embedding.coeFn_mk, keyS_tr]

theorem kc_of_iso {m : Gr V} {m' : Gr W} (h : Iso m m') : kc m = kc m' := by
  obtain ⟨E, rfl⟩ := h; exact (kc_tr E m).symm

end KcTr

end

end M413

end PartComp

section PartBuild

open Equiv Finset
open scoped Classical

namespace M413

noncomputable section

section Embed

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

theorem inc_map_inj {f : U → V} (hf : Function.Injective f) (u : U) (x : Sym2 U) :
    inc (f u) (Sym2.map f x) = inc u x := by
  have h1 : (Sym2.map f x = s(f u, f u)) ↔ x = s(u, u) := by
    rw [show s(f u, f u) = Sym2.map f s(u, u) by simp]
    exact (Sym2.map.injective hf).eq_iff
  have h2 : f u ∈ Sym2.map f x ↔ u ∈ x := by
    rw [Sym2.mem_map]
    constructor
    · rintro ⟨a, ha, hau⟩; rwa [hf hau] at ha
    · intro h; exact ⟨u, h, rfl⟩
  unfold inc
  simp only [h1, h2]

/-- Degrees agree along an embedding when no edge leaves the image at `f u`. -/
theorem deg_embed {f : U → V} (hf : Function.Injective f) (m : Gr V) (m' : Gr U)
    (hm : ∀ x, m (Sym2.map f x) = m' x) (u : U)
    (hzero : ∀ w, (∀ c, f c ≠ w) → m s(f u, w) = 0) : deg m (f u) = deg m' u := by
  unfold deg
  rw [← Finset.sum_subset (Finset.subset_univ (univ.image (Sym2.map f)))]
  · rw [Finset.sum_image (fun x _ y _ h => Sym2.map.injective hf h)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hm, inc_map_inj hf]
  · intro e _ he
    by_cases hinc : inc (f u) e = 0
    · rw [hinc, mul_zero]
    · have hmem : f u ∈ e := by
        by_contra hn
        apply hinc
        unfold inc
        rw [if_neg, if_neg hn]
        rintro rfl; exact hn (Sym2.mem_mk_left _ _)
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hmem
      by_cases hw : ∃ c, f c = w
      · obtain ⟨c, rfl⟩ := hw
        exact absurd (Finset.mem_image.mpr ⟨s(u, c), mem_univ _, by simp⟩) he
      · push_neg at hw
        rw [hzero w hw]; simp

end Embed

section ResProps

variable {V : Type*} [Fintype V] [DecidableEq V] (m : Gr V)

theorem reg_res (hm : Reg m) {S : Finset V} (hS : S ∈ comps m) : Reg (res m S) := by
  intro x
  rw [← deg_embed (f := Subtype.val) Subtype.val_injective m (res m S) (fun _ => rfl) x]
  · exact hm _
  · intro w hw
    apply zero_of_comp_ne m
    intro h
    have hx : comp m x.1 = S := (mem_iff_comp_eq m hS).mp x.2
    apply hw ⟨w, (mem_iff_comp_eq m hS).mpr (h.symm.trans hx)⟩
    rfl

theorem conn_res {S : Finset V} (hS : S ∈ comps m) : Conn (res m S) := by
  have lift : ∀ (a : V) (ha : a ∈ S) (b : V), Rr m a b → ∀ hb : b ∈ S,
      Relation.ReflTransGen (adj (res m S)) ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a ha b hab
    induction hab with
    | refl => intro _; exact Relation.ReflTransGen.refl
    | @tail b c hab' hbc ih =>
      intro hc
      have hbS : b ∈ S := by
        rw [mem_iff_comp_eq m hS] at ha ⊢
        rw [← ha, comp_eq_iff]; exact Rr_symm m hab'
      refine (ih hbS).tail ⟨fun h => hbc.1 (congrArg Subtype.val h), ?_⟩
      exact hbc.2
  intro x y
  apply lift x.1 x.2 y.1 _ y.2
  have hx := (mem_iff_comp_eq m hS).mp x.2
  have hy := (mem_iff_comp_eq m hS).mp y.2
  rw [← comp_eq_iff, hx, hy]

theorem card_pos_of_mem_comps {S : Finset V} (hS : S ∈ comps m) : 0 < #S := by
  obtain ⟨v, -, rfl⟩ := mem_image.mp hS
  exact Finset.card_pos.mpr ⟨v, self_mem_comp m v⟩

theorem sum_card_comps : ∑ S ∈ comps m, #S = Fintype.card V := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := comp m) (t := comps m)
    (fun v _ => comp_mem_comps m v)]
  refine Finset.sum_congr rfl fun S hS => ?_
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and]
  exact (mem_iff_comp_eq m hS)

end ResProps

/-! ## Disjoint sums of graphs -/

section Block

variable {T : Type*} [Fintype T] [DecidableEq T] {B : T → Type*} [∀ t, Fintype (B t)]
  [∀ t, DecidableEq (B t)] (g : ∀ t, Gr (B t))

def bs : Gr (Σ t, B t) := fun e =>
  if h : ∃ p : Σ t, Sym2 (B t), Sym2.map (Sigma.mk p.1) p.2 = e then g h.choose.1 h.choose.2
  else 0

theorem mk_inj {t t' : T} {x : Sym2 (B t)} {x' : Sym2 (B t')}
    (h : Sym2.map (Sigma.mk t) x = Sym2.map (Sigma.mk t') x') :
    (⟨t, x⟩ : Σ t, Sym2 (B t)) = ⟨t', x'⟩ := by
  induction x using Sym2.ind with
  | _ a b =>
    have hmem : (⟨t, a⟩ : Σ t, B t) ∈ Sym2.map (Sigma.mk t') x' := by
      rw [← h]; exact Sym2.mem_map.mpr ⟨a, Sym2.mem_mk_left _ _, rfl⟩
    obtain ⟨c, -, hc⟩ := Sym2.mem_map.mp hmem
    have htt : t' = t := congrArg Sigma.fst hc
    subst htt
    have := Sym2.map.injective sigma_mk_injective h
    rw [this]

theorem bs_map (t : T) (x : Sym2 (B t)) : bs g (Sym2.map (Sigma.mk t) x) = g t x := by
  have h : ∃ p : Σ t, Sym2 (B t), Sym2.map (Sigma.mk p.1) p.2 = Sym2.map (Sigma.mk t) x :=
    ⟨⟨t, x⟩, rfl⟩
  unfold bs
  rw [dif_pos h]
  have hp := mk_inj h.choose_spec
  generalize h.choose = p at hp ⊢
  obtain ⟨t', x'⟩ := p
  cases hp
  rfl

theorem bs_cross {a b : Σ t, B t} (h : a.1 ≠ b.1) : bs g s(a, b) = 0 := by
  unfold bs
  rw [dif_neg]
  rintro ⟨p, hp⟩
  have ha : a ∈ Sym2.map (Sigma.mk p.1) p.2 := by rw [hp]; exact Sym2.mem_mk_left _ _
  have hb : b ∈ Sym2.map (Sigma.mk p.1) p.2 := by rw [hp]; exact Sym2.mem_mk_right _ _
  obtain ⟨c, -, rfl⟩ := Sym2.mem_map.mp ha
  obtain ⟨d, -, rfl⟩ := Sym2.mem_map.mp hb
  exact h rfl

theorem reg_bs (hg : ∀ t, Reg (g t)) : Reg (bs g) := by
  rintro ⟨t, a⟩
  rw [show (⟨t, a⟩ : Σ t, B t) = Sigma.mk t a from rfl,
    deg_embed sigma_mk_injective (bs g) (g t) (bs_map g t) a]
  · exact hg t a
  · intro w hw
    apply bs_cross
    intro h
    obtain ⟨t', c⟩ := w
    simp only at h
    subst h
    exact hw c rfl

theorem adj_bs_fst {a b : Σ t, B t} (h : adj (bs g) a b) : a.1 = b.1 := by
  by_contra hne
  have := h.2
  rw [bs_cross g hne] at this
  exact absurd this (by decide)

theorem Rr_bs_fst {a b : Σ t, B t} (h : Rr (bs g) a b) : a.1 = b.1 := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (adj_bs_fst g hbc)

theorem Rr_bs_of_conn (t : T) (hc : Conn (g t)) (a b : B t) :
    Rr (bs g) ⟨t, a⟩ ⟨t, b⟩ := by
  have := hc a b
  induction this with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    refine ih.tail ⟨fun h => hbc.1 (sigma_mk_injective h), ?_⟩
    have := bs_map g t s(b, c)
    rw [Sym2.map_mk] at this
    rw [this]; exact hbc.2

def blk (t : T) : Finset (Σ t, B t) := univ.filter fun v => v.1 = t

theorem comp_bs (hc : ∀ t, Conn (g t)) (t : T) (a : B t) : comp (bs g) ⟨t, a⟩ = blk t := by
  ext ⟨t', b⟩
  rw [mem_comp]
  simp only [blk, mem_filter, mem_univ, true_and]
  constructor
  · intro h; exact (Rr_bs_fst g h).symm
  · intro h; subst h; exact Rr_bs_of_conn g t' (hc t') a b

theorem comps_bs (hc : ∀ t, Conn (g t)) (hne : ∀ t, Nonempty (B t)) :
    comps (bs g) = univ.image blk := by
  ext S
  simp only [comps, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨t, a⟩, rfl⟩; exact ⟨t, (comp_bs g hc t a).symm⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨a⟩ := hne t
    exact ⟨⟨t, a⟩, comp_bs g hc t a⟩

theorem blk_injective (hne : ∀ t, Nonempty (B t)) : Function.Injective (blk (B := B)) := by
  intro t t' h
  obtain ⟨a⟩ := hne t
  have : (⟨t, a⟩ : Σ t, B t) ∈ blk t' := by rw [← h]; simp [blk]
  simpa [blk] using this

theorem iso_blk (t : T) : Iso (g t) (res (bs g) (blk t)) := by
  let ε : B t ≃ {v // v ∈ blk (B := B) t} := Equiv.ofBijective
    (fun a => ⟨⟨t, a⟩, by simp [blk]⟩)
    ⟨fun a b h => sigma_mk_injective (congrArg Subtype.val h), fun ⟨⟨t', c⟩, hv⟩ => by
      simp only [blk, mem_filter, mem_univ, true_and] at hv
      subst hv; exact ⟨c, rfl⟩⟩
  refine ⟨ε, funext fun x => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, Sym2.map ε y = x := ⟨Sym2.map ε.symm x, by simp [Sym2.map_map]⟩
  have h1 : Sym2.map ε.symm (Sym2.map ε y) = y := by rw [Sym2.map_map]; simp
  rw [tr_apply, h1]
  simp only [res, Sym2.map_map]
  rw [show (Subtype.val ∘ ε) = Sigma.mk t from rfl, bs_map]

theorem keyS_blk (t : T) : keyS (bs g) (blk t) = key (g t) :=
  (key_eq_iff _ _).mpr (iso_blk g t).symm

theorem kc_bs (hc : ∀ t, Conn (g t)) (hne : ∀ t, Nonempty (B t)) (κ : K) :
    kc (bs g) κ = #(univ.filter fun t => key (g t) = κ) := by
  unfold kc
  rw [comps_bs g hc hne, Finset.filter_image, Finset.card_image_of_injective _ (blk_injective hne)]
  congr 1
  apply Finset.filter_congr
  intro t _
  simp only [Function.comp, keyS_blk]

end Block

end

end M413

end PartBuild

section PartCount

open Finset Polynomial

namespace M413

noncomputable section

/-- Geometric series truncated at degree `n`, in steps of `w`. -/
def G (n w : ℕ) : ℕ[X] := ∑ t ∈ range (n / w + 1), X ^ (t * w)

theorem count_geom {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (w : Ω → ℕ) (hw : ∀ x, 0 < w x)
    {n N : ℕ} (hN : N ≤ n) :
    #((Fintype.piFinset fun _ : Ω => range (n + 1)).filter fun f => ∑ x, f x * w x = N) =
      (∏ x, G n (w x)).coeff N := by
  unfold G
  rw [Finset.prod_univ_sum]
  simp_rw [Finset.prod_pow_eq_pow_sum, Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow]
  rw [Finset.sum_boole]
  push_cast
  congr 1
  ext f
  simp only [mem_filter, Fintype.mem_piFinset, mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x => ?_, h2.symm⟩
    have hx : f x * w x ≤ N := by
      rw [← h2]; exact Finset.single_le_sum (f := fun x => f x * w x) (fun _ _ => Nat.zero_le _)
        (mem_univ x)
    have := (Nat.le_div_iff_mul_le (hw x)).mpr (hx.trans hN)
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun x => ?_, h2.symm⟩
    have hx : f x * w x ≤ N := by
      rw [h2]; exact Finset.single_le_sum (f := fun x => f x * w x) (fun _ _ => Nat.zero_le _)
        (mem_univ x)
    have : f x ≤ f x * w x := Nat.le_mul_of_pos_right _ (hw x)
    omega

/-- Functions `Fin c → ℕ` with a given sum. -/
theorem card_sum_eq {c n i : ℕ} (hi : i ≤ n) :
    #((Fintype.piFinset fun _ : Fin c => range (n + 1)).filter fun f => ∑ y, f y = i) =
      c.multichoose i := by
  have hc : c.multichoose i = (#(univ : Finset (Fin c))).multichoose i := by
    rw [Finset.card_univ, Fintype.card_fin]
  rw [hc, ← Finset.card_finsuppAntidiag_nat_eq_multichoose (s := (univ : Finset (Fin c))) i]
  refine Finset.card_bij' (fun f _ => Finsupp.equivFunOnFinite.symm f) (fun g _ => ⇑g) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [mem_filter] at hf
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, by simp⟩
    simpa using hf.2
  · intro g hg
    rw [Finset.mem_finsuppAntidiag] at hg
    simp only [mem_filter, Fintype.mem_piFinset, mem_range]
    refine ⟨fun y => ?_, by simpa using hg.1⟩
    have : g y ≤ i := by
      rw [← hg.1]
      exact Finset.single_le_sum (f := fun y => g y) (fun _ _ => Nat.zero_le _) (mem_univ y)
    omega
  · intro f _; simp
  · intro g _; simp

theorem coeff_G_pow {c j n k : ℕ} (hj : 0 < j) (hk : k ≤ n) :
    ((G n j) ^ c).coeff k =
      (∑ i ∈ range (n / j + 1), Polynomial.monomial (i * j) (c.multichoose i)).coeff k := by
  rw [← Fin.prod_const, ← count_geom (fun _ => j) (fun _ => hj) hk]
  rw [Polynomial.finset_sum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases hd : j ∣ k
  · obtain ⟨i, rfl⟩ := hd
    rw [Finset.sum_eq_single i]
    · rw [if_pos (by ring), ← card_sum_eq (n := n) (show i ≤ n from ?_)]
      · congr 1
        apply Finset.filter_congr
        intro f _
        rw [← Finset.sum_mul, mul_comm]
        exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hj h, fun h => by rw [h]⟩
      · exact (Nat.le_mul_of_pos_left i hj).trans hk
    · intro b _ hb
      rw [if_neg]
      intro h
      apply hb
      have : b * j = i * j := by rw [h]; ring
      exact Nat.eq_of_mul_eq_mul_right hj this
    · intro hi
      exfalso; apply hi
      rw [mem_range]
      have : i ≤ n / j := (Nat.le_div_iff_mul_le hj).mpr (by nlinarith)
      omega
  · rw [Finset.sum_eq_zero]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _ h
      apply hd
      rw [← h, ← Finset.sum_mul]
      exact Dvd.intro_left _ rfl
    · intro i _
      rw [if_neg]
      rintro rfl
      exact hd (Dvd.intro_left _ rfl)

theorem coeff_mul_congr {P1 P2 Q1 Q2 : ℕ[X]} {N : ℕ} (hP : ∀ k ≤ N, P1.coeff k = P2.coeff k)
    (hQ : ∀ k ≤ N, Q1.coeff k = Q2.coeff k) : ∀ k ≤ N, (P1 * Q1).coeff k = (P2 * Q2).coeff k := by
  intro k hk
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [hP x.1 (by omega), hQ x.2 (by omega)]

theorem coeff_prod_congr {ι : Type*} (J : Finset ι) (P Q : ι → ℕ[X]) {N : ℕ}
    (h : ∀ j ∈ J, ∀ k ≤ N, (P j).coeff k = (Q j).coeff k) :
    ∀ k ≤ N, (∏ j ∈ J, P j).coeff k = (∏ j ∈ J, Q j).coeff k := by
  classical
  induction J using Finset.induction_on with
  | empty => intro k _; simp
  | insert a J ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact coeff_mul_congr (h a (mem_insert_self _ _))
      (ih fun j hj => h j (mem_insert_of_mem hj))

/-- The count of weighted multisets of classes as a coefficient. -/
theorem count_classes {β : ℕ → Type*} [∀ j, DecidableEq (β j)] (O : ∀ j, Finset (β j)) (n : ℕ) :
    #((Fintype.piFinset fun _ : ((Icc 1 n).sigma O) => range (n + 1)).filter
        fun f => ∑ x : ((Icc 1 n).sigma O), f x * (x : Σ j, β j).1 = n) =
      (∏ j ∈ Icc 1 n, ∑ i ∈ range (n / j + 1),
        Polynomial.monomial (i * j) ((#(O j)).multichoose i)).coeff n := by
  classical
  have hw : ∀ x : ((Icc 1 n).sigma O), 0 < (x : Σ j, β j).1 := by
    intro x
    have := x.2
    rw [Finset.mem_sigma, Finset.mem_Icc] at this
    omega
  rw [count_geom (fun x : ((Icc 1 n).sigma O) => (x : Σ j, β j).1) hw le_rfl]
  rw [Finset.prod_coe_sort ((Icc 1 n).sigma O) (fun x => G n x.1), Finset.prod_sigma]
  simp_rw [Finset.prod_const]
  refine coeff_prod_congr _ _ _ (fun j hj k hk => ?_) n le_rfl
  rw [Finset.mem_Icc] at hj
  exact coeff_G_pow (by omega) hk

end

end M413

end PartCount

section PartMain

open Equiv Finset Polynomial
open scoped Classical
open OMA.S_mo_413238

namespace M413

noncomputable section

def RegF (n : ℕ) : Finset (Gr (Fin n)) := univ.filter fun m => Reg m

theorem reg_of_mem {n : ℕ} {m : Gr (Fin n)} (h : m ∈ RegF n) : Reg m := by
  simpa [RegF] using h

theorem sum_fixed (n : ℕ) :
    ∑ σ : Perm (Fin n), fixedCount σ = n.factorial * #((RegF n).image orbT) := by
  simp_rw [fixedCount_eq]
  have := burnside (fun σ : Perm (Fin n) => fun m : Gr (Fin n) => tr σ m) tr_one tr_mul (RegF n)
    (fun σ m hm => by
      simp only [RegF, mem_filter, mem_univ, true_and] at hm ⊢; exact reg_tr σ hm)
  rw [Fintype.card_perm, Fintype.card_fin] at this
  exact this

def ConnOrb (j : ℕ) : Finset (Finset (Gr (Fin j))) :=
  (univ.filter fun m : Gr (Fin j) => Reg m ∧ Conn m).image orbT

theorem connectedCount_eq (j : ℕ) : connectedCount j = #(ConnOrb j) := by
  simp only [connectedCount, ConnOrb]
  congr 1
  ext O
  simp only [mem_image, mem_filter, mem_univ, true_and]
  exact Iff.rfl

abbrev Om (n : ℕ) : Finset K := (Icc 1 n).sigma ConnOrb

def validF (n : ℕ) : Finset (Om n → ℕ) :=
  (Fintype.piFinset fun _ : Om n => range (n + 1)).filter
    fun f => ∑ x : Om n, f x * (x : Σ j, Finset (Gr (Fin j))).1 = n

variable {n : ℕ}

theorem keyS_mem {m : Gr (Fin n)} (hm : Reg m) {S : Finset (Fin n)} (hS : S ∈ comps m) :
    keyS m S ∈ Om n := by
  rw [Finset.mem_sigma]
  refine ⟨?_, ?_⟩
  · show Fintype.card {v // v ∈ S} ∈ Icc 1 n
    rw [Fintype.card_coe, Finset.mem_Icc]
    exact ⟨card_pos_of_mem_comps m hS, (Finset.card_le_univ S).trans (by simp)⟩
  · show orbT (tr _ (res m S)) ∈ ConnOrb _
    refine mem_image.mpr ⟨_, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨reg_tr _ (reg_res m hm hS), conn_tr _ (conn_res m hS)⟩

theorem kc_eq_zero {m : Gr (Fin n)} (hm : Reg m) {κ : K} (hκ : κ ∉ Om n) : kc m κ = 0 := by
  unfold kc
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS h
  exact hκ (h ▸ keyS_mem hm hS)

def kcO (m : Gr (Fin n)) : Om n → ℕ := fun x => kc m x.1

theorem kcO_mem {m : Gr (Fin n)} (hm : Reg m) : kcO m ∈ validF n := by
  simp only [validF, mem_filter, Fintype.mem_piFinset, mem_range]
  refine ⟨fun x => ?_, ?_⟩
  · have h1 : kc m x.1 ≤ #(comps m) := Finset.card_filter_le _ _
    have h2 : #(comps m) ≤ n := (Finset.card_image_le).trans (by simp)
    show kc m x.1 < n + 1
    omega
  · have hsum := sum_card_comps m
    rw [Fintype.card_fin] at hsum
    conv_rhs => rw [← hsum]
    have h1 : ∑ S ∈ comps m, #S = ∑ S ∈ comps m, (keyS m S).1 :=
      Finset.sum_congr rfl fun S _ => (Fintype.card_coe S).symm
    rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := keyS m) (t := Om n)
      (fun S hS => keyS_mem hm hS), ← Finset.sum_coe_sort (Om n)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_filter.mp hS).2]), Finset.sum_const,
      smul_eq_mul]
    rfl

theorem orbT_eq_iff_kcO {m m' : Gr (Fin n)} (hm : Reg m) (hm' : Reg m') :
    orbT m = orbT m' ↔ kcO m = kcO m' := by
  rw [orbT_eq_iff]
  constructor
  · intro h
    have := kc_of_iso h
    funext x
    simp only [kcO, this]
  · intro h
    apply iso_of_kc
    funext κ
    by_cases hκ : κ ∈ Om n
    · exact congrFun h ⟨κ, hκ⟩
    · rw [kc_eq_zero hm hκ, kc_eq_zero hm' hκ]

theorem card_image_eq_of_iff {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (s : Finset α)
    (f : α → β) (g : α → γ) (h : ∀ a ∈ s, ∀ b ∈ s, f a = f b ↔ g a = g b) :
    #(s.image f) = #(s.image g) := by
  have e1 : (s.image fun a => (f a, g a)).image Prod.fst = s.image f := by
    rw [Finset.image_image]; rfl
  have e2 : (s.image fun a => (f a, g a)).image Prod.snd = s.image g := by
    rw [Finset.image_image]; rfl
  have hfst : #((s.image fun a => (f a, g a)).image Prod.fst) =
      #(s.image fun a => (f a, g a)) := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    simp only at hxy
    exact Prod.ext hxy ((h a ha b hb).mp hxy)
  have hsnd : #((s.image fun a => (f a, g a)).image Prod.snd) =
      #(s.image fun a => (f a, g a)) := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    simp only at hxy
    exact Prod.ext ((h a ha b hb).mpr hxy) hxy
  rw [← e1, ← e2, hfst, hsnd]

theorem pos_of_om (x : Om n) : 0 < (x : K).1 := by
  have := x.2
  rw [Finset.mem_sigma, Finset.mem_Icc] at this
  omega

theorem exists_of_valid {f : Om n → ℕ} (hf : f ∈ validF n) :
    ∃ m : Gr (Fin n), Reg m ∧ kcO m = f := by
  have hrep : ∀ x : Om n, ∃ r : Gr (Fin (x : K).1), Reg r ∧ Conn r ∧ orbT r = (x : K).2 := by
    intro x
    have := x.2
    rw [Finset.mem_sigma] at this
    obtain ⟨r, hr, he⟩ := mem_image.mp this.2
    simp only [mem_filter, mem_univ, true_and] at hr
    exact ⟨r, hr.1, hr.2, he⟩
  choose rep hreg hconn horb using hrep
  have hne : ∀ t : (Σ x : Om n, Fin (f x)), Nonempty (Fin ((t.1 : K).1)) :=
    fun t => ⟨⟨0, pos_of_om t.1⟩⟩
  have hcard : Fintype.card (Σ t : (Σ x : Om n, Fin (f x)), Fin ((t.1 : K).1)) = n := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact (mem_filter.mp hf).2
  let g : ∀ t : (Σ x : Om n, Fin (f x)), Gr (Fin ((t.1 : K).1)) := fun t => rep t.1
  refine ⟨tr (Fintype.equivFinOfCardEq hcard) (bs g), reg_tr _ (reg_bs g fun t => hreg t.1), ?_⟩
  funext x
  simp only [kcO]
  rw [kc_tr, kc_bs g (fun t => hconn t.1) hne]
  have hkey : ∀ t : (Σ x : Om n, Fin (f x)), key (g t) = (t.1 : K) := fun t => by
    show key (rep t.1) = _
    rw [key_fin, horb]
  simp_rw [hkey]
  have hiff : ∀ t : (Σ x : Om n, Fin (f x)), ((t.1 : K) = (x : K)) ↔ t.1 = x :=
    fun t => Subtype.ext_iff.symm
  simp_rw [hiff]
  rw [Finset.card_filter, Fintype.sum_sigma, Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [hy]
  · intro h; exact absurd (mem_univ x) h

theorem orbits_count (n : ℕ) :
    #((RegF n).image orbT) = (∏ j ∈ Icc 1 n, ∑ i ∈ range (n / j + 1),
      Polynomial.monomial (i * j) ((#(ConnOrb j)).multichoose i)).coeff n := by
  rw [card_image_eq_of_iff (RegF n) orbT kcO
    (fun a ha b hb => orbT_eq_iff_kcO (reg_of_mem ha) (reg_of_mem hb))]
  have himg : (RegF n).image kcO = validF n := by
    ext f
    constructor
    · intro hf
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hf
      exact kcO_mem (reg_of_mem hm)
    · intro hf
      obtain ⟨m, hm, rfl⟩ := exists_of_valid hf
      exact mem_image.mpr ⟨m, by simp [RegF, hm], rfl⟩
  rw [himg]
  exact count_classes (β := fun j => Finset (Gr (Fin j))) ConnOrb n

theorem split_last (c : ℕ → ℕ) (hn : 1 ≤ n) :
    (∏ j ∈ Icc 1 n, ∑ i ∈ range (n / j + 1),
        Polynomial.monomial (i * j) ((c j).multichoose i)).coeff n =
      c n + (∏ j ∈ Ico 1 n, ∑ i ∈ range (n / j + 1),
        Polynomial.monomial (i * j) ((c j).multichoose i)).coeff n := by
  set P := ∏ j ∈ Ico 1 n, ∑ i ∈ range (n / j + 1),
    Polynomial.monomial (i * j) ((c j).multichoose i) with hP
  have hP0 : P.coeff 0 = 1 := by
    rw [hP, Polynomial.coeff_zero_prod]
    apply Finset.prod_eq_one
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      rw [Polynomial.coeff_monomial, if_neg]
      intro h
      rcases Nat.mul_eq_zero.mp h with h | h <;> omega
    · intro h; exact absurd (by simp) h
  rw [← Finset.Ico_insert_right hn, Finset.prod_insert (by simp), Nat.div_self (by omega)]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [zero_mul, one_mul, Nat.multichoose_zero_right, Nat.multichoose_one_right]
  rw [add_mul, Polynomial.coeff_add]
  have h1 : (Polynomial.monomial 0 1 : ℕ[X]) * P = P := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, mul_one, map_one, one_mul]
  have h2 := Polynomial.coeff_monomial_mul P n 0 (c n)
  rw [zero_add] at h2
  rw [← hP, h1, h2, hP0, mul_one, add_comm]

end

end M413

end PartMain

open M413 in
theorem OMA.solution : type_of% @OMA.S_mo_413238.main := by
  intro n hn
  rw [sum_fixed, orbits_count]
  congr 1
  simp_rw [← connectedCount_eq]
  rw [split_last OMA.S_mo_413238.connectedCount hn]
  rfl
