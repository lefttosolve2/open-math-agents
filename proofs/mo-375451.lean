import OMAStatements.S_mo_375451
import Mathlib

namespace OMA.X_mo_375451

open LaurentPolynomial

abbrev RR := LaurentPolynomial (ZMod 3)

theorem three_eq : (3 : RR) = 0 := by
  rw [← map_ofNat (LaurentPolynomial.C : ZMod 3 →+* RR) 3]
  have h3 : (OfNat.ofNat 3 : ZMod 3) = 0 := rfl
  rw [h3, map_zero]

theorem T_inj' {m k : ℤ} (h : (T m : RR) = T k) : m = k := by
  have h1 := congrArg LaurentPolynomial.degree h
  simpa [LaurentPolynomial.degree_T] using h1

structure P where
  a : RR
  b : RR
  c : RR
  n : ℤ

theorem P.ext {p q : P} (ha : p.a = q.a) (hb : p.b = q.b) (hc : p.c = q.c) (hn : p.n = q.n) :
    p = q := by
  cases p; cases q; simp_all

noncomputable instance : Mul P := ⟨fun p q => ⟨q.a + p.a * T q.n, T p.n * q.b + p.b, q.c + p.a * q.b + p.c, p.n + q.n⟩⟩
noncomputable instance : One P := ⟨⟨0, 0, 0, 0⟩⟩
noncomputable instance : Inv P := ⟨fun p => ⟨-(p.a * T (-p.n)), -(T (-p.n) * p.b),
  p.a * T (-p.n) * p.b - p.c, -p.n⟩⟩

@[simp] theorem mul_a (p q : P) : (p * q).a = q.a + p.a * T q.n := rfl
@[simp] theorem mul_b (p q : P) : (p * q).b = T p.n * q.b + p.b := rfl
@[simp] theorem mul_c (p q : P) : (p * q).c = q.c + p.a * q.b + p.c := rfl
@[simp] theorem mul_n (p q : P) : (p * q).n = p.n + q.n := rfl
@[simp] theorem one_a : (1 : P).a = 0 := rfl
@[simp] theorem one_b : (1 : P).b = 0 := rfl
@[simp] theorem one_c : (1 : P).c = 0 := rfl
@[simp] theorem one_n : (1 : P).n = 0 := rfl
@[simp] theorem inv_a (p : P) : (p⁻¹).a = -(p.a * T (-p.n)) := rfl
@[simp] theorem inv_b (p : P) : (p⁻¹).b = -(T (-p.n) * p.b) := rfl
@[simp] theorem inv_c (p : P) : (p⁻¹).c = p.a * T (-p.n) * p.b - p.c := rfl
@[simp] theorem inv_n (p : P) : (p⁻¹).n = -p.n := rfl

noncomputable instance : Group P := Group.ofLeftAxioms
  (fun p q r => by
    apply P.ext <;> simp only [mul_a, mul_b, mul_c, mul_n, T_add] <;> ring)
  (fun p => by apply P.ext <;> simp [T_zero])
  (fun p => by
    apply P.ext <;> simp only [mul_a, mul_b, mul_c, mul_n, inv_a, inv_b, inv_c, inv_n, one_a, one_b,
      one_c, one_n]
    · rw [neg_mul, mul_assoc, ← T_add, neg_add_cancel, T_zero]; ring
    · ring
    · ring
    · ring)

noncomputable def piH : P →* Multiplicative ℤ where
  toFun p := Multiplicative.ofAdd p.n
  map_one' := rfl
  map_mul' _ _ := rfl

theorem n_zpow (p : P) (k : ℤ) : (p ^ k).n = k * p.n := by
  have := congrArg Multiplicative.toAdd (map_zpow piH p k)
  simpa [piH, toAdd_zpow] using this

theorem n_pow (p : P) (k : ℕ) : (p ^ k).n = k * p.n := by
  have := congrArg Multiplicative.toAdd (map_pow piH p k)
  simpa [piH, toAdd_pow] using this

theorem cube (p : P) (hp : p.n = 0) : p ^ 3 = 1 := by
  have h3 := three_eq
  rw [pow_succ, pow_succ, pow_one]
  apply P.ext <;> simp only [mul_a, mul_b, mul_c, mul_n, one_a, one_b, one_c, one_n, hp, T_zero, add_zero, mul_one]
  · linear_combination p.a * h3
  · linear_combination p.b * h3
  · linear_combination (p.c + p.a * p.b) * h3

theorem TT (m : ℤ) : (T m : RR) * T (-m) = 1 := by rw [← T_add, add_neg_cancel, T_zero]

noncomputable def S : Subgroup P where
  carrier := {p | p.b = T p.n * invert p.a}
  mul_mem' := by
    intro p q hp hq
    simp only [Set.mem_setOf_eq] at *
    rw [mul_b, mul_a, mul_n, hp, hq, map_add, map_mul, invert_T, T_add]
    linear_combination (-(T p.n * invert p.a)) * TT q.n
  one_mem' := by
    show (1 : P).b = T (1 : P).n * invert (1 : P).a
    simp
  inv_mem' := by
    intro p hp
    simp only [Set.mem_setOf_eq] at *
    rw [inv_b, inv_a, inv_n, hp, map_neg, map_mul, invert_T, neg_neg]
    ring

noncomputable def t0 : P := ⟨0, 0, 0, 1⟩
noncomputable def x0 : P := ⟨1, 1, 0, 0⟩
noncomputable def G : Subgroup P := Subgroup.closure {t0, x0}

theorem t0_mem : t0 ∈ G := Subgroup.subset_closure (by simp)
theorem x0_mem : x0 ∈ G := Subgroup.subset_closure (by simp)

theorem G_le_S : G ≤ S := by
  rw [G, Subgroup.closure_le]
  intro p hp
  rcases hp with rfl | rfl
  · show (0 : RR) = T 1 * invert 0
    simp
  · show (1 : RR) = T 0 * invert 1
    simp

noncomputable def tz (m : ℤ) : P := ⟨0, 0, 0, m⟩

noncomputable def tzH : Multiplicative ℤ →* P where
  toFun m := tz m.toAdd
  map_one' := rfl
  map_mul' a b := by apply P.ext <;> simp [tz]

theorem tz_mem (m : ℤ) : tz m ∈ G := by
  have : tz m = t0 ^ m := by
    have h := map_zpow tzH (Multiplicative.ofAdd 1) m
    have e : (Multiplicative.ofAdd (1:ℤ)) ^ m = Multiplicative.ofAdd m := by
      rw [← ofAdd_zsmul]; simp
    rw [e] at h
    exact h
  rw [this]; exact Subgroup.zpow_mem _ t0_mem m

noncomputable def xm (m : ℤ) : P := tz m * x0 * (tz m)⁻¹
theorem xm_a (m : ℤ) : (xm m).a = T (-m) := by simp [xm, tz, x0]
theorem xm_n (m : ℤ) : (xm m).n = 0 := by simp [xm, tz, x0]
theorem xm_mem (m : ℤ) : xm m ∈ G :=
  G.mul_mem (G.mul_mem (tz_mem m) x0_mem) (G.inv_mem (tz_mem m))
theorem xm_inj : Function.Injective xm := by
  intro m k h
  have h1 := congrArg P.a h
  rw [xm_a, xm_a] at h1
  have := T_inj' h1; omega

theorem G_inf : Infinite G :=
  Infinite.of_injective (fun m : ℤ => (⟨xm m, xm_mem m⟩ : G))
    (fun m k h => xm_inj (congrArg Subtype.val h))

theorem G_fg : Group.FG G := by
  rw [Group.fg_iff_subgroup_fg]
  classical
  exact ⟨{t0, x0}, by simp [G]⟩

theorem memK {p : P} (h : p ∈ piH.ker) : p.n = 0 := by
  rw [MonoidHom.mem_ker] at h
  simpa [piH] using h

noncomputable def ab : piH.ker →* Multiplicative (RR × RR) where
  toFun p := Multiplicative.ofAdd (p.1.a, p.1.b)
  map_one' := rfl
  map_mul' p q := by
    have hp := memK p.2
    have hq := memK q.2
    rw [← ofAdd_add]
    congr 1
    refine Prod.ext ?_ ?_
    · simp [hq, add_comm]
    · simp [hp, add_comm]

noncomputable def cz : Multiplicative RR →* piH.ker where
  toFun c := ⟨⟨0, 0, c.toAdd, 0⟩, by rw [MonoidHom.mem_ker]; rfl⟩
  map_one' := rfl
  map_mul' a b := by
    apply Subtype.ext
    apply P.ext <;> simp [add_comm]

theorem ker_le : ab.ker ≤ cz.range := by
  intro p hp
  rw [MonoidHom.mem_ker] at hp
  have h : (p.1.a, p.1.b) = ((0 : RR), (0 : RR)) := hp
  simp only [Prod.mk.injEq] at h
  have hn := memK p.2
  refine ⟨Multiplicative.ofAdd p.1.c, ?_⟩
  apply Subtype.ext
  apply P.ext <;> simp [cz, h.1, h.2, hn]

theorem K_solv : Group.IsSolvable piH.ker := solvable_of_ker_le_range cz ab ker_le

theorem P_solv : Group.IsSolvable P := by
  haveI := K_solv
  exact solvable_of_ker_le_range piH.ker.subtype piH (by rw [Subgroup.range_subtype])

theorem G_solv : Group.IsSolvable G := by
  haveI := P_solv
  exact solvable_of_solvable_injective (f := G.subtype) Subtype.val_injective

theorem cubeG (g : G) (hg : (g : P).n = 0) : g ^ 3 = 1 :=
  Subtype.ext (by rw [SubmonoidClass.coe_pow, cube _ hg]; rfl)

theorem not_vc : ¬ OMA.S_mo_375451.IsVirtuallyCyclic G := by
  rintro ⟨H, hfin, hcyc⟩
  haveI := G_inf
  haveI : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨m, k, hmk, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun m : ℤ => (((⟨xm m, xm_mem m⟩ : G)) : G ⧸ H))
  have he' : (⟨xm m, xm_mem m⟩ : G)⁻¹ * ⟨xm k, xm_mem k⟩ ∈ H := QuotientGroup.eq.mp he
  have yn : (((⟨xm m, xm_mem m⟩ : G)⁻¹ * ⟨xm k, xm_mem k⟩ : G) : P).n = 0 := by
    simp [xm_n]
  have y1 : ((⟨xm m, xm_mem m⟩ : G)⁻¹ * ⟨xm k, xm_mem k⟩ : G) ≠ 1 := by
    intro h
    rw [inv_mul_eq_one] at h
    exact hmk (xm_inj (congrArg Subtype.val h))
  generalize ((⟨xm m, xm_mem m⟩ : G)⁻¹ * ⟨xm k, xm_mem k⟩ : G) = y at he' yn y1
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨y, he'⟩)
  have hfo : IsOfFinOrder g := by
    rw [isOfFinOrder_iff_zpow_eq_one]
    refine ⟨j * 3, ?_, ?_⟩
    · intro h0
      have : j = 0 := by omega
      rw [this, zpow_zero] at hj
      exact y1 (congrArg Subtype.val hj).symm
    · rw [zpow_mul, hj, zpow_ofNat]
      apply Subtype.ext
      rw [SubmonoidClass.coe_pow]
      exact cubeG y yn
  have hcard : Nat.card H ≠ 0 := by
    rw [← orderOf_eq_card_of_forall_mem_zpowers hg]; exact hfo.orderOf_pos.ne'
  have hG : Nat.card G ≠ 0 := by
    rw [← H.index_mul_card]; exact mul_ne_zero hfin.index_ne_zero hcard
  haveI := Nat.finite_of_card_ne_zero hG
  exact not_finite G

section RS
variable {m n : ℤ} {hm : m ≠ 0} {hn : n ≠ 0}

theorem rs_mul_coeff (x y : OMA.S_mo_375451.RatSemidirect m n hm hn) :
    (x * y).coeff = x.coeff + ((m : ℚ) / (n : ℚ)) ^ x.exp * y.coeff := rfl
theorem rs_mul_exp (x y : OMA.S_mo_375451.RatSemidirect m n hm hn) :
    (x * y).exp = x.exp + y.exp := rfl
theorem rs_one_coeff : (1 : OMA.S_mo_375451.RatSemidirect m n hm hn).coeff = 0 := rfl
theorem rs_one_exp : (1 : OMA.S_mo_375451.RatSemidirect m n hm hn).exp = 0 := rfl

def rsx : OMA.S_mo_375451.RatSemidirect m n hm hn := ⟨1, ⟨1, 0, by simp⟩, 0⟩
def rsy : OMA.S_mo_375451.RatSemidirect m n hm hn := ⟨0, ⟨0, 0, by simp⟩, 1⟩

theorem rsx_pow (k : ℕ) : ((rsx : OMA.S_mo_375451.RatSemidirect m n hm hn) ^ k).coeff = k ∧
    ((rsx : OMA.S_mo_375451.RatSemidirect m n hm hn) ^ k).exp = 0 := by
  induction k with
  | zero => simp [rs_one_coeff, rs_one_exp]
  | succ k ih =>
    rw [pow_succ, rs_mul_coeff, rs_mul_exp, ih.1, ih.2]
    simp [rsx]

def expH : OMA.S_mo_375451.RatSemidirect m n hm hn →* Multiplicative ℤ where
  toFun z := Multiplicative.ofAdd z.exp
  map_one' := rfl
  map_mul' _ _ := rfl

theorem no_rs (f : OMA.S_mo_375451.RatSemidirect m n hm hn →* G) (hf : Function.Injective f) :
    False := by
  let ν : OMA.S_mo_375451.RatSemidirect m n hm hn →* Multiplicative ℤ := (piH.comp G.subtype).comp f
  have key : ∀ z, ν z = 1 → z ^ 3 = 1 := by
    intro z hz
    apply hf
    rw [map_pow, map_one]
    apply cubeG
    simpa [ν, piH] using hz
  have hx3 : (rsx : OMA.S_mo_375451.RatSemidirect m n hm hn) ^ 3 ≠ 1 := by
    intro h
    have h1 := congrArg OMA.S_mo_375451.RatSemidirect.coeff h
    rw [(rsx_pow 3).1, rs_one_coeff] at h1
    norm_num at h1
  obtain ⟨t, ht⟩ : ∃ t, ν rsx = Multiplicative.ofAdd t := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, ν rsy = Multiplicative.ofAdd s := ⟨_, rfl⟩
  have htn : t ≠ 0 := by
    intro h; apply hx3; apply key; rw [ht, h]; rfl
  have hw := key ((rsx : OMA.S_mo_375451.RatSemidirect m n hm hn) ^ s * rsy ^ (-t)) (by
    rw [map_mul, map_zpow, map_zpow, ht, hs, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add,
      ofAdd_eq_one, smul_eq_mul, smul_eq_mul]
    ring)
  have e := congrArg expH hw
  rw [map_pow, map_mul, map_zpow, map_zpow, map_one] at e
  have e2 := congrArg Multiplicative.toAdd e
  simp [toAdd_pow, toAdd_mul, toAdd_zpow, expH, rsx, rsy] at e2
  exact htn e2

end RS

section LL
variable {p : ℕ}

theorem ll_mul_lamps (x y : OMA.S_mo_375451.Lamplighter p) :
    (x * y).lamps = x.lamps + y.lamps.equivMapDomain (Equiv.addRight x.pos) := rfl
theorem ll_mul_pos (x y : OMA.S_mo_375451.Lamplighter p) : (x * y).pos = x.pos + y.pos := rfl
theorem ll_inv_lamps (x : OMA.S_mo_375451.Lamplighter p) :
    (x⁻¹).lamps = -(x.lamps.equivMapDomain (Equiv.addRight (-x.pos))) := rfl
theorem ll_inv_pos (x : OMA.S_mo_375451.Lamplighter p) : (x⁻¹).pos = -x.pos := rfl
theorem ll_one_lamps : (1 : OMA.S_mo_375451.Lamplighter p).lamps = 0 := rfl
theorem ll_one_pos : (1 : OMA.S_mo_375451.Lamplighter p).pos = 0 := rfl
theorem ll_ext {x y : OMA.S_mo_375451.Lamplighter p} (h1 : x.lamps = y.lamps) (h2 : x.pos = y.pos) :
    x = y := by
  cases x; cases y; simp_all

noncomputable def dl : OMA.S_mo_375451.Lamplighter p := ⟨Finsupp.single 0 1, 0⟩
noncomputable def tl : OMA.S_mo_375451.Lamplighter p := ⟨0, 1⟩

theorem dl_pow (k : ℕ) : ((dl : OMA.S_mo_375451.Lamplighter p) ^ k).lamps = Finsupp.single 0 (k : ZMod p) ∧
    ((dl : OMA.S_mo_375451.Lamplighter p) ^ k).pos = 0 := by
  induction k with
  | zero => simp [ll_one_lamps, ll_one_pos]
  | succ k ih =>
    rw [pow_succ, ll_mul_lamps, ll_mul_pos, ih.1, ih.2]
    simp [dl, Finsupp.single_add]

theorem emd0 (x : ℤ →₀ ZMod p) : x.equivMapDomain (Equiv.addRight 0) = x := by
  ext i
  rw [Finsupp.equivMapDomain_apply]
  congr 1
  show i + -0 = i
  simp

theorem ll_comm (u v : OMA.S_mo_375451.Lamplighter p) (hu : u.pos = 0) (hv : v.pos = 0) :
    u * v = v * u := by
  apply ll_ext
  · rw [ll_mul_lamps, ll_mul_lamps, hu, hv]
    rw [emd0, emd0, add_comm]
  · rw [ll_mul_pos, ll_mul_pos, hu, hv]

theorem cl_lamps : ((tl : OMA.S_mo_375451.Lamplighter p) * dl * tl⁻¹).lamps = Finsupp.single 1 1 := by
  simp [ll_mul_lamps, ll_inv_lamps, ll_mul_pos, tl, dl]

theorem cl_pos : ((tl : OMA.S_mo_375451.Lamplighter p) * dl * tl⁻¹).pos = 0 := by
  simp [ll_mul_pos, ll_inv_pos, tl, dl]

theorem conj_a (g k : P) (hk : k.n = 0) : (g * k * g⁻¹).a = k.a * T (-g.n) := by
  simp only [mul_a, inv_a, inv_n, hk, T_zero]
  ring

theorem conj_b (g k : P) (hk : k.n = 0) : (g * k * g⁻¹).b = T g.n * k.b := by
  simp only [mul_b, mul_n, inv_b, inv_n, hk, add_zero]
  linear_combination (-g.b) * TT g.n

theorem central (k g : P) (hn : k.n = 0) (ha : k.a = 0) (hb : k.b = 0) : g * k = k * g := by
  apply P.ext <;> simp [hn, ha, hb] <;> (try ring)

theorem no_ll (hp : p.Prime) (f : OMA.S_mo_375451.Lamplighter p →* G) (hf : Function.Injective f) :
    False := by
  haveI := Fact.mk hp
  let F : OMA.S_mo_375451.Lamplighter p →* P := G.subtype.comp f
  have hF : Function.Injective F := Subtype.val_injective.comp hf
  have keyF : ∀ z, (F z).n = 0 → z ^ 3 = 1 := by
    intro z hz
    apply hf
    rw [map_pow, map_one]
    exact cubeG _ hz
  have hdp : (dl : OMA.S_mo_375451.Lamplighter p) ^ p = 1 := by
    apply ll_ext
    · rw [(dl_pow p).1, ZMod.natCast_self, Finsupp.single_zero]; rfl
    · rw [(dl_pow p).2]; rfl
  have hk : (F dl).n = 0 := by
    have h1 := congrArg P.n (show F dl ^ p = 1 by rw [← map_pow, hdp, map_one])
    rw [n_pow, one_n] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd (by exact_mod_cast h) hp.ne_zero
    · exact h
  have hs : (F tl).n ≠ 0 := by
    intro h
    have h3 := keyF tl h
    have h4 := congrArg Multiplicative.toAdd (congrArg (fun x : OMA.S_mo_375451.Lamplighter p =>
      Multiplicative.ofAdd x.pos) h3)
    simp only [toAdd_ofAdd, ll_one_pos] at h4
    rw [pow_succ, pow_succ, pow_one, ll_mul_pos, ll_mul_pos] at h4
    simp [tl] at h4
  have hS : (F dl).b = T (F dl).n * invert (F dl).a := G_le_S (f dl).2
  rw [hk, T_zero, one_mul] at hS
  have hcomm : F dl * F (tl * dl * tl⁻¹) = F (tl * dl * tl⁻¹) * F dl := by
    rw [← map_mul, ← map_mul, ll_comm _ _ (by rfl) cl_pos]
  have hconj : F (tl * dl * tl⁻¹) = F tl * F dl * (F tl)⁻¹ := by
    rw [map_mul, map_mul, map_inv]
  rw [hconj] at hcomm
  have hc := congrArg P.c hcomm
  simp only [mul_c] at hc
  rw [conj_a _ _ hk, conj_b _ _ hk, hS] at hc
  have hz : (F dl).a * invert (F dl).a * (T (F tl).n - T (-(F tl).n)) = 0 := by
    linear_combination hc
  have hne : (T (F tl).n : RR) - T (-(F tl).n) ≠ 0 := by
    intro h
    have := T_inj' (sub_eq_zero.mp h)
    omega
  have ha : (F dl).a = 0 := by
    rcases mul_eq_zero.mp hz with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact h
      · exact (map_eq_zero_iff _ (invert : RR ≃ₐ[ZMod 3] RR).injective).mp h
    · exact absurd h hne
  have hb : (F dl).b = 0 := by rw [hS, ha, map_zero]
  have hfix : F (tl * dl * tl⁻¹) = F dl := by
    rw [hconj, central _ _ hk ha hb, mul_inv_cancel_right]
  have hl := congrArg OMA.S_mo_375451.Lamplighter.lamps (hF hfix)
  rw [cl_lamps] at hl
  have hl2 : (Finsupp.single (1 : ℤ) (1 : ZMod p)) = Finsupp.single 0 1 := hl
  have := (Finsupp.single_left_inj (one_ne_zero : (1 : ZMod p) ≠ 0)).mp hl2
  omega

end LL

end OMA.X_mo_375451

theorem OMA.solution : type_of% @OMA.S_mo_375451.main := by
  intro h
  rcases h OMA.X_mo_375451.G OMA.X_mo_375451.G_inf OMA.X_mo_375451.G_solv OMA.X_mo_375451.G_fg
      OMA.X_mo_375451.not_vc with ⟨m, n, hm, hn, f, hf⟩ | ⟨p, hp, f, hf⟩
  · exact OMA.X_mo_375451.no_rs f hf
  · exact OMA.X_mo_375451.no_ll hp f hf
