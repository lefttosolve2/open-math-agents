import OMAStatements.S_arxiv_2509_19940

open Finset OMA.S_arxiv_2509_19940

namespace OMA.P_arxiv_2509_19940

/-! ### Section 1: Basic properties of `Iso`, `Divides`, cycles, and periodic points -/

private lemma iso_refl {V : Type} (f : V → V) : Iso f f :=
  ⟨Equiv.refl V, fun _ => rfl⟩

private lemma iso_symm {V W : Type} {f : V → V} {g : W → W} (h : Iso f g) : Iso g f := by
  rcases h with ⟨e, he⟩
  refine ⟨e.symm, fun w => ?_⟩
  apply e.injective
  simp [he]

private lemma iso_trans {U V W : Type} {f : U → U} {g : V → V} {h : W → W}
    (h1 : Iso f g) (h2 : Iso g h) : Iso f h := by
  rcases h1 with ⟨e1, he1⟩
  rcases h2 with ⟨e2, he2⟩
  exact ⟨e1.trans e2, fun u => by simp [he1, he2]⟩

private lemma iso_prod {U₁ U₂ V₁ V₂ : Type} {f₁ : U₁ → U₁} {f₂ : U₂ → U₂}
    {g₁ : V₁ → V₁} {g₂ : V₂ → V₂} (h1 : Iso f₁ g₁) (h2 : Iso f₂ g₂) :
    Iso (Prod.map f₁ f₂) (Prod.map g₁ g₂) := by
  rcases h1 with ⟨e1, he1⟩
  rcases h2 with ⟨e2, he2⟩
  exact ⟨Equiv.prodCongr e1 e2, fun ⟨u₁, u₂⟩ => Prod.ext (he1 u₁) (he2 u₂)⟩

private lemma iso_sum {U₁ U₂ V₁ V₂ : Type} {f₁ : U₁ → U₁} {f₂ : U₂ → U₂}
    {g₁ : V₁ → V₁} {g₂ : V₂ → V₂} (h1 : Iso f₁ g₁) (h2 : Iso f₂ g₂) :
    Iso (Sum.map f₁ f₂) (Sum.map g₁ g₂) := by
  rcases h1 with ⟨e1, he1⟩
  rcases h2 with ⟨e2, he2⟩
  refine ⟨Equiv.sumCongr e1 e2, fun u => ?_⟩
  cases u with
  | inl u₁ => simp [he1]
  | inr u₂ => simp [he2]

private lemma iso_iterate {V W : Type} {f : V → V} {g : W → W} (e : V ≃ W)
    (he : ∀ v, e (f v) = g (e v)) (n : ℕ) (v : V) :
    e (f^[n] v) = g^[n] (e v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, he]

private lemma divides_of_iso_right {U V W : Type} {x : U → U} {a : V → V} {b : W → W}
    (hd : Divides x a) (hi : Iso a b) : Divides x b := by
  rcases hd with ⟨n, y, hy⟩
  exact ⟨n, y, iso_trans hy hi⟩

private lemma divides_of_fintype {U V W : Type} [Fintype V] {x : U → U} {y : V → V} {a : W → W}
    (h : Iso (Prod.map x y) a) : Divides x a := by
  let e := Fintype.equivFin V
  let y' : Fin (Fintype.card V) → Fin (Fintype.card V) := fun i => e (y (e.symm i))
  have hy : Iso y' y := ⟨e.symm, fun i => by simp [y']⟩
  exact ⟨Fintype.card V, y', iso_trans (iso_prod (iso_refl x) hy) h⟩

private lemma isPrime_elim {V A B : Type} [Fintype A] [Fintype B]
    {x : V → V} {a : A → A} {b : B → B}
    (hx : IsPrime x) (hd : Divides x (Prod.map a b)) : Divides x a ∨ Divides x b := by
  let ea := Fintype.equivFin A
  let eb := Fintype.equivFin B
  let a' : Fin (Fintype.card A) → Fin (Fintype.card A) := fun i => ea (a (ea.symm i))
  let b' : Fin (Fintype.card B) → Fin (Fintype.card B) := fun i => eb (b (eb.symm i))
  have ha : Iso a a' := ⟨ea, fun v => by simp [a']⟩
  have hb : Iso b b' := ⟨eb, fun v => by simp [b']⟩
  have hd' : Divides x (Prod.map a' b') := divides_of_iso_right hd (iso_prod ha hb)
  rcases hx.2 _ _ a' b' hd' with h1 | h2
  · left; exact divides_of_iso_right h1 (iso_symm ha)
  · right; exact divides_of_iso_right h2 (iso_symm hb)

/-- Standard directed cycle `C_m` on `Fin m` (`m ≥ 1`). -/
private def cyc (m : ℕ) : Fin m → Fin m := finRotate m

private lemma cyc_iterate (m : ℕ) [NeZero m] (n : ℕ) (i : Fin m) :
    (cyc m)^[n] i = ⟨(i.val + n) % m, Nat.mod_lt _ (NeZero.pos m)⟩ := by
  induction n generalizing i with
  | zero =>
    ext; simp [Nat.mod_eq_of_lt i.isLt]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    ext
    simp only [cyc, finRotate_apply, Fin.val_add, Fin.val_one']
    rw [Nat.add_mod _ n, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
      Nat.add_mod i.val, Nat.add_mod (1 % m), Nat.mod_mod,
      ← Nat.add_mod 1 n, ← Nat.add_mod, Nat.add_comm 1 n]

private lemma cyc_iterate_eq_self_iff (m : ℕ) [NeZero m] (n : ℕ) (i : Fin m) :
    (cyc m)^[n] i = i ↔ m ∣ n := by
  rw [cyc_iterate, Fin.ext_iff]
  simp only
  constructor
  · intro h
    have h1 : (i.val + n) % m = i.val % m := by rw [h, Nat.mod_eq_of_lt i.isLt]
    have h2 : i.val + n ≡ i.val [MOD m] := h1
    have h3 : n ≡ 0 [MOD m] := Nat.ModEq.add_left_cancel' i.val (by simpa using h2)
    exact Nat.dvd_of_mod_eq_zero h3
  · rintro ⟨q, rfl⟩
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]

/-- `C_m × C_m ≅ Fin m × C_m` (with `id` on `Fin m`). -/
private lemma iso_cyc_mul_cyc (m : ℕ) [NeZero m] :
    Iso (Prod.map (cyc m) (cyc m)) (Prod.map (id : Fin m → Fin m) (cyc m)) := by
  let e : Fin m × Fin m ≃ Fin m × Fin m :=
    { toFun := fun p => (p.2 - p.1, p.1)
      invFun := fun p => (p.2, p.1 + p.2)
      left_inv := fun ⟨a, b⟩ => by ext <;> simp
      right_inv := fun ⟨a, b⟩ => by ext <;> simp }
  refine ⟨e, fun ⟨a, b⟩ => ?_⟩
  ext
  · change (cyc m b - cyc m a).val = (b - a).val
    cases m with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ m' =>
      have h1 : cyc (m' + 1) b = b + 1 := by simp [cyc]
      have h2 : cyc (m' + 1) a = a + 1 := by simp [cyc]
      rw [h1, h2]
      simp [add_sub_add_right_eq_sub]
  · rfl

/-- Periodic points of a functional digraph `f : V → V`. -/
private def IsPeriodic {V : Type} (f : V → V) (v : V) : Prop :=
  ∃ m : ℕ, 0 < m ∧ f^[m] v = v

/-- The minimal positive period of a periodic vertex `v`. -/
private noncomputable def per {V : Type} (f : V → V) (v : V) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ f^[m] v = v}

private lemma per_pos {V : Type} {f : V → V} {v : V} (hv : IsPeriodic f v) : 0 < per f v :=
  (Nat.sInf_mem hv).1

private lemma iterate_per {V : Type} {f : V → V} {v : V} (hv : IsPeriodic f v) :
    f^[per f v] v = v :=
  (Nat.sInf_mem hv).2

private lemma per_dvd_iff {V : Type} {f : V → V} {v : V} (hv : IsPeriodic f v) (n : ℕ) :
    per f v ∣ n ↔ f^[n] v = v := by
  constructor
  · rintro ⟨q, rfl⟩
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, iterate_per hv, ih]
  · intro hn
    by_contra hndvd
    have hrem_pos : 0 < n % per f v := Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
    have hrem_lt : n % per f v < per f v := Nat.mod_lt n (per_pos hv)
    have hdiv : per f v * (n / per f v) + n % per f v = n := Nat.div_add_mod n (per f v)
    have hq : f^[per f v * (n / per f v)] v = v := by
      have : per f v ∣ per f v * (n / per f v) := dvd_mul_right _ _
      induction (n / per f v) with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, Function.iterate_add_apply, iterate_per hv, ih]
    have hrem_eq : f^[n % per f v] v = v := by
      have h1 := hn
      rw [← hdiv, add_comm, Function.iterate_add_apply, hq] at h1
      exact h1
    have hle : per f v ≤ n % per f v := Nat.sInf_le ⟨hrem_pos, hrem_eq⟩
    omega

private lemma isPeriodic_iterate {V : Type} {f : V → V} {v : V} (hv : IsPeriodic f v) (n : ℕ) :
    IsPeriodic f (f^[n] v) := by
  rcases hv with ⟨m, hm, hmv⟩
  exact ⟨m, hm, by rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hmv]⟩

private lemma per_iterate {V : Type} {f : V → V} {v : V} (hv : IsPeriodic f v) (n : ℕ) :
    per f (f^[n] v) = per f v := by
  have hv' := isPeriodic_iterate hv n
  apply Nat.dvd_antisymm
  · rw [per_dvd_iff hv']
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, iterate_per hv]
  · rw [per_dvd_iff hv]
    have h1 : f^[per f (f^[n] v)] (f^[n] v) = f^[n] v := iterate_per hv'
    -- Use periodicity of v to cancel f^[n]
    rcases hv with ⟨m, hm, hmv⟩
    have hpow : ∀ r, f^[r * m] v = v := by
      intro r
      induction r with
      | zero => simp
      | succ r ih => rw [Nat.succ_mul, Function.iterate_add_apply, hmv, ih]
    obtain ⟨r, hr⟩ : ∃ r, n ≤ r * m := ⟨n, Nat.le_mul_of_pos_right n hm⟩
    have hback : f^[r * m - n] (f^[n] v) = v := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hr, hpow r]
    calc
      f^[per f (f^[n] v)] v = f^[per f (f^[n] v)] (f^[r * m - n] (f^[n] v)) := by rw [hback]
      _ = f^[r * m - n] (f^[per f (f^[n] v)] (f^[n] v)) := by
            rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
      _ = f^[r * m - n] (f^[n] v) := by rw [h1]
      _ = v := hback

private lemma exists_periodic_iterate {V : Type} [Fintype V] (f : V → V) (v : V) :
    ∃ r : ℕ, IsPeriodic f (f^[r] v) := by
  have hnotinj : ¬ Function.Injective (fun n : ℕ => f^[n] v) := by
    intro hinj
    have : Finite ℕ := Finite.of_injective _ hinj
    exact not_finite ℕ
  rw [Function.not_injective_iff] at hnotinj
  obtain ⟨a, b, hab, hne⟩ := hnotinj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨a, b - a, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hab.symm]
  · refine ⟨b, a - b, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le, hab]

private lemma isPeriodic_prod_iff {V W : Type} {f : V → V} {g : W → W} (v : V) (w : W) :
    IsPeriodic (Prod.map f g) (v, w) ↔ IsPeriodic f v ∧ IsPeriodic g w := by
  constructor
  · rintro ⟨m, hm, heq⟩
    have h1 : (Prod.map f g)^[m] (v, w) = (f^[m] v, g^[m] w) := by
      induction m with
      | zero => rfl
      | succ m ih => simp [Function.iterate_succ_apply', ih]
    rw [h1, Prod.mk.injEq] at heq
    exact ⟨⟨m, hm, heq.1⟩, ⟨m, hm, heq.2⟩⟩
  · rintro ⟨⟨m1, hm1, h1⟩, ⟨m2, hm2, h2⟩⟩
    refine ⟨m1 * m2, Nat.mul_pos hm1 hm2, ?_⟩
    have hprod : (Prod.map f g)^[m1 * m2] (v, w) = (f^[m1 * m2] v, g^[m1 * m2] w) := by
      generalize m1 * m2 = n
      induction n with
      | zero => rfl
      | succ n ih => simp [Function.iterate_succ_apply', ih]
    rw [hprod, Prod.mk.injEq]
    constructor
    · rw [← per_dvd_iff ⟨m1, hm1, h1⟩]
      exact dvd_mul_of_dvd_left ((per_dvd_iff ⟨m1, hm1, h1⟩ m1).mpr h1) m2
    · rw [← per_dvd_iff ⟨m2, hm2, h2⟩]
      exact dvd_mul_of_dvd_right ((per_dvd_iff ⟨m2, hm2, h2⟩ m2).mpr h2) m1

private lemma per_prod {V W : Type} {f : V → V} {g : W → W} {v : V} {w : W}
    (hv : IsPeriodic f v) (hw : IsPeriodic g w) :
    per (Prod.map f g) (v, w) = Nat.lcm (per f v) (per g w) := by
  have hvw : IsPeriodic (Prod.map f g) (v, w) := (isPeriodic_prod_iff v w).mpr ⟨hv, hw⟩
  have hiter : ∀ n, (Prod.map f g)^[n] (v, w) = (f^[n] v, g^[n] w) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply', ih]
  apply Nat.dvd_antisymm
  · rw [per_dvd_iff hvw, hiter, Prod.mk.injEq, ← per_dvd_iff hv, ← per_dvd_iff hw]
    exact ⟨Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩
  · apply Nat.lcm_dvd
    · rw [per_dvd_iff hv]
      have h := iterate_per hvw
      rw [hiter, Prod.mk.injEq] at h
      exact h.1
    · rw [per_dvd_iff hw]
      have h := iterate_per hvw
      rw [hiter, Prod.mk.injEq] at h
      exact h.2

private lemma iso_per {V W : Type} {f : V → V} {g : W → W} (e : V ≃ W)
    (he : ∀ v, e (f v) = g (e v)) (v : V) :
    (IsPeriodic f v ↔ IsPeriodic g (e v)) ∧ (IsPeriodic f v → per g (e v) = per f v) := by
  have hiff : IsPeriodic f v ↔ IsPeriodic g (e v) := by
    constructor
    · rintro ⟨m, hm, hmv⟩
      exact ⟨m, hm, by rw [← iso_iterate e he m v, hmv]⟩
    · rintro ⟨m, hm, hmv⟩
      refine ⟨m, hm, e.injective ?_⟩
      rw [iso_iterate e he m v, hmv]
  refine ⟨hiff, fun hv => ?_⟩
  have hv' := hiff.mp hv
  apply Nat.dvd_antisymm
  · rw [per_dvd_iff hv', ← iso_iterate e he, iterate_per hv]
  · rw [per_dvd_iff hv]
    apply e.injective
    rw [iso_iterate e he, iterate_per hv']

private lemma per_le_card_periodic {V : Type} [Fintype V] [DecidableEq V]
    (f : V → V) [DecidablePred (IsPeriodic f)] {v : V} (hv : IsPeriodic f v) :
    per f v ≤ (Finset.univ.filter (IsPeriodic f)).card := by
  let orb : Fin (per f v) → V := fun i => f^[i.val] v
  have hinj : Function.Injective orb := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hper := per_iterate hv i.val
      have hdvd : per f (f^[i.val] v) ∣ (j.val - i.val) := by
        rw [per_dvd_iff (isPeriodic_iterate hv i.val), ← Function.iterate_add_apply,
          Nat.sub_add_cancel hlt.le]
        exact hij.symm
      rw [hper] at hdvd
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    · have hper := per_iterate hv j.val
      have hdvd : per f (f^[j.val] v) ∣ (i.val - j.val) := by
        rw [per_dvd_iff (isPeriodic_iterate hv j.val), ← Function.iterate_add_apply,
          Nat.sub_add_cancel hgt.le]
        exact hij
      rw [hper] at hdvd
      have := Nat.le_of_dvd (by omega) hdvd
      omega
  have hsub : Finset.univ.image orb ⊆ Finset.univ.filter (IsPeriodic f) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, isPeriodic_iterate hv i.val⟩
  calc
    per f v = Fintype.card (Fin (per f v)) := (Fintype.card_fin _).symm
    _ = (Finset.univ.image orb).card := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ (Finset.univ.filter (IsPeriodic f)).card := Finset.card_le_card hsub

private lemma eq_per_of_card_eq {V : Type} [Fintype V] [DecidableEq V]
    (f : V → V) [DecidablePred (IsPeriodic f)] {v : V} (hv : IsPeriodic f v)
    (hcard : (Finset.univ.filter (IsPeriodic f)).card = per f v) :
    ∀ w : V, IsPeriodic f w → per f w = per f v := by
  let orb : Fin (per f v) → V := fun i => f^[i.val] v
  have hinj : Function.Injective orb := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hper := per_iterate hv i.val
      have hdvd : per f (f^[i.val] v) ∣ (j.val - i.val) := by
        rw [per_dvd_iff (isPeriodic_iterate hv i.val), ← Function.iterate_add_apply,
          Nat.sub_add_cancel hlt.le]
        exact hij.symm
      rw [hper] at hdvd
      have := Nat.le_of_dvd (by omega) hdvd; omega
    · have hper := per_iterate hv j.val
      have hdvd : per f (f^[j.val] v) ∣ (i.val - j.val) := by
        rw [per_dvd_iff (isPeriodic_iterate hv j.val), ← Function.iterate_add_apply,
          Nat.sub_add_cancel hgt.le]
        exact hij
      rw [hper] at hdvd
      have := Nat.le_of_dvd (by omega) hdvd; omega
  have hsub : Finset.univ.image orb ⊆ Finset.univ.filter (IsPeriodic f) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, isPeriodic_iterate hv i.val⟩
  have hcard_eq : (Finset.univ.image orb).card = (Finset.univ.filter (IsPeriodic f)).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hcard]
  have heq : Finset.univ.image orb = Finset.univ.filter (IsPeriodic f) :=
    Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
  intro w hw
  have hmem : w ∈ Finset.univ.image orb := by
    rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
  rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩
  exact per_iterate hv i.val

/-! ### Section 2 (Lemma 2): Every prime functional digraph is connected -/

private def SameComp {V : Type} (f : V → V) (u v : V) : Prop :=
  ∃ a b : ℕ, f^[a] u = f^[b] v

private lemma sameComp_refl {V : Type} (f : V → V) (u : V) : SameComp f u u :=
  ⟨0, 0, rfl⟩

private lemma sameComp_symm {V : Type} {f : V → V} {u v : V} (h : SameComp f u v) :
    SameComp f v u := by
  rcases h with ⟨a, b, hab⟩; exact ⟨b, a, hab.symm⟩

private lemma sameComp_trans {V : Type} {f : V → V} {u v w : V}
    (h1 : SameComp f u v) (h2 : SameComp f v w) : SameComp f u w := by
  rcases h1 with ⟨a, b, hab⟩
  rcases h2 with ⟨c, d, hcd⟩
  refine ⟨a + c, b + d, ?_⟩
  rw [add_comm a c, Function.iterate_add_apply, hab, ← Function.iterate_add_apply,
    add_comm c b, Function.iterate_add_apply, hcd, ← Function.iterate_add_apply]

private lemma sameComp_step {V : Type} (f : V → V) (u : V) : SameComp f u (f u) :=
  ⟨1, 0, rfl⟩

private lemma sameComp_periodic_eq_per {V : Type} {f : V → V} {u v : V}
    (hu : IsPeriodic f u) (hv : IsPeriodic f v) (h : SameComp f u v) :
    per f u = per f v := by
  rcases h with ⟨a, b, hab⟩
  have h1 := per_iterate hu a
  have h2 := per_iterate hv b
  rw [hab] at h1
  omega

private lemma prime_connected {k : ℕ} (hk : 0 < k) (x : Fin k → Fin k) (hprime : IsPrime x) :
    ∀ u v : Fin k, SameComp x u v := by
  classical
  by_contra hnotconn
  push Not at hnotconn
  obtain ⟨u₀, v₀, hnot_uv⟩ := hnotconn
  -- Find a periodic vertex x₀ with maximal period ℓ
  have hper_nonempty : (Finset.univ.filter (IsPeriodic x)).Nonempty := by
    obtain ⟨r, hr⟩ := exists_periodic_iterate x ⟨0, hk⟩
    exact ⟨x^[r] ⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    Finset.exists_max_image (Finset.univ.filter (IsPeriodic x)) (per x) hper_nonempty
  have hx₀_per : IsPeriodic x x₀ := (Finset.mem_filter.mp hx₀_mem).2
  set ℓ := per x x₀
  have hℓ_pos : 0 < ℓ := per_pos hx₀_per
  have hℓ_max : ∀ v : Fin k, IsPeriodic x v → per x v ≤ ℓ := fun v hv =>
    hx₀_max v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
  -- Split Fin k into X₁ = {u | SameComp x u x₀} and X₂ = {u | ¬ SameComp x u x₀}
  let X1 := {u : Fin k // SameComp x u x₀}
  let X2 := {u : Fin k // ¬ SameComp x u x₀}
  have hX1_ne : Nonempty X1 := ⟨⟨x₀, sameComp_refl x x₀⟩⟩
  have hX2_ne : Nonempty X2 := by
    by_cases h1 : SameComp x u₀ x₀
    · exact ⟨⟨v₀, fun h2 => hnot_uv (sameComp_trans h1 (sameComp_symm h2))⟩⟩
    · exact ⟨⟨u₀, h1⟩⟩
  let f1 : X1 → X1 := fun u => ⟨x u.1, sameComp_trans (sameComp_symm (sameComp_step x u.1)) u.2⟩
  let f2 : X2 → X2 := fun u => ⟨x u.1, fun h => u.2 (sameComp_trans (sameComp_step x u.1) h)⟩
  have hsplit : Iso x (Sum.map f1 f2) := by
    let e : Fin k ≃ X1 ⊕ X2 :=
      { toFun := fun u => if h : SameComp x u x₀ then Sum.inl ⟨u, h⟩ else Sum.inr ⟨u, h⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun u => by by_cases h : SameComp x u x₀ <;> simp [h]
        right_inv := fun z => by
          cases z with
          | inl a => simp [a.2]
          | inr b => simp [b.2] }
    refine ⟨e, fun u => ?_⟩
    by_cases h : SameComp x u x₀
    · have hx : SameComp x (x u) x₀ := sameComp_trans (sameComp_symm (sameComp_step x u)) h
      simp [e, h, hx, f1]
    · have hx : ¬ SameComp x (x u) x₀ := fun h' => h (sameComp_trans (sameComp_step x u) h')
      simp [e, h, hx, f2]
  -- Pick a prime p > max ℓ k
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max ℓ k + 1)
  haveI : NeZero p := ⟨Nat.ne_of_gt hp_prime.pos⟩
  have hp_gt_ℓ : ℓ < p := by omega
  have hp_gt_k : k < p := by omega
  -- Define A = C_p and B = (C_p × X1) ⊕ (Fin p × X2)
  let A_fn : Fin p → Fin p := cyc p
  let B_fn : (Fin p × X1) ⊕ (Fin p × X2) → (Fin p × X1) ⊕ (Fin p × X2) :=
    Sum.map (Prod.map (cyc p) f1) (Prod.map (id : Fin p → Fin p) f2)
  -- Show x ∣ A_fn × B_fn via Y = Fin p × Fin p (with id × cyc p)
  have hdiv_AB : Divides x (Prod.map A_fn B_fn) := by
    let Y_fn : Fin p × Fin p → Fin p × Fin p := Prod.map (id : Fin p → Fin p) (cyc p)
    have h1 : Iso (Prod.map x Y_fn) (Prod.map (Sum.map f1 f2) Y_fn) :=
      iso_prod hsplit (iso_refl Y_fn)
    have h2 : Iso (Prod.map (Sum.map f1 f2) Y_fn)
        (Sum.map (Prod.map f1 Y_fn) (Prod.map f2 Y_fn)) :=
      ⟨Equiv.sumProdDistrib X1 X2 (Fin p × Fin p), fun z => by rcases z with ⟨u | u, y⟩ <;> rfl⟩
    have h3a : Iso (Prod.map f1 Y_fn) (Prod.map A_fn (Prod.map (cyc p) f1)) := by
      have ha1 : Iso (Prod.map f1 Y_fn) (Prod.map Y_fn f1) :=
        ⟨Equiv.prodComm _ _, fun _ => rfl⟩
      have ha2 : Iso (Prod.map Y_fn f1) (Prod.map (Prod.map (cyc p) (cyc p)) f1) :=
        iso_prod (iso_symm (iso_cyc_mul_cyc p)) (iso_refl f1)
      have ha3 : Iso (Prod.map (Prod.map (cyc p) (cyc p)) f1)
          (Prod.map A_fn (Prod.map (cyc p) f1)) :=
        ⟨Equiv.prodAssoc _ _ _, fun _ => rfl⟩
      exact iso_trans ha1 (iso_trans ha2 ha3)
    have h3b : Iso (Prod.map f2 Y_fn) (Prod.map A_fn (Prod.map (id : Fin p → Fin p) f2)) := by
      let e : X2 × (Fin p × Fin p) ≃ Fin p × (Fin p × X2) :=
        { toFun := fun ⟨u, i, j⟩ => (j, i, u)
          invFun := fun ⟨j, i, u⟩ => (u, i, j)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact ⟨e, fun _ => rfl⟩
    have h4 : Iso (Sum.map (Prod.map A_fn (Prod.map (cyc p) f1))
        (Prod.map A_fn (Prod.map (id : Fin p → Fin p) f2))) (Prod.map A_fn B_fn) :=
      ⟨(Equiv.prodSumDistrib (Fin p) (Fin p × X1) (Fin p × X2)).symm,
        fun z => by cases z <;> rfl⟩
    exact divides_of_fintype (iso_trans h1 (iso_trans h2 (iso_trans (iso_sum h3a h3b) h4)))
  -- Apply primality of x
  rcases isPrime_elim hprime hdiv_AB with hdivA | hdivB
  · -- x ∣ C_p is impossible because 2 ≤ k < p and p is prime
    rcases hdivA with ⟨m, y, ⟨e, _⟩⟩
    have hcard : k * m = p := by
      have := Fintype.card_congr e
      simpa [Fintype.card_prod, Fintype.card_fin] using this
    have hk_ge2 : 2 ≤ k := by
      obtain ⟨a⟩ := hX1_ne
      obtain ⟨b⟩ := hX2_ne
      have hne : a.1 ≠ b.1 := fun h => b.2 (h ▸ a.2)
      have hsub : ({a.1, b.1} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne, Finset.card_univ, Fintype.card_fin] at this
      exact this
    have hdvd : k ∣ p := ⟨m, hcard.symm⟩
    rcases hp_prime.eq_one_or_self_of_dvd k hdvd with hk1 | hkp <;> omega
  · -- x ∣ B_fn is impossible by periodic-vertex period analysis
    rcases hdivB with ⟨m, y, ⟨e, he⟩⟩
    -- Count periodic vertices of B_fn vs x × y
    have hper_e : (Finset.univ.filter (IsPeriodic (Prod.map x y))).card =
        (Finset.univ.filter (IsPeriodic B_fn)).card := by
      refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
      · intro z hz
        rw [Finset.mem_filter] at hz ⊢
        exact ⟨Finset.mem_univ _, (iso_per e he z).1.mp hz.2⟩
      · intro z₁ _ z₂ _ h; exact e.injective h
      · intro w hw
        rw [Finset.mem_filter] at hw
        refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩
        exact (iso_per e he (e.symm w)).1.mpr (by simpa using hw.2)
    have hcard_prod : (Finset.univ.filter (IsPeriodic (Prod.map x y))).card =
        (Finset.univ.filter (IsPeriodic x)).card * (Finset.univ.filter (IsPeriodic y)).card := by
      have hfilt : Finset.univ.filter (IsPeriodic (Prod.map x y)) =
          (Finset.univ.filter (IsPeriodic x)) ×ˢ (Finset.univ.filter (IsPeriodic y)) := by
        ext ⟨u, v⟩
        simp [isPeriodic_prod_iff]
      rw [hfilt, Finset.card_product]
    have hcard_B : (Finset.univ.filter (IsPeriodic B_fn)).card =
        p * (Finset.univ.filter (IsPeriodic x)).card := by
      -- Map periodic points of B_fn bijectively to Fin p × {u | IsPeriodic x u}
      have hper_f1 : ∀ a : X1, IsPeriodic f1 a ↔ IsPeriodic x a.1 := by
        intro a
        have hiter : ∀ n, (f1^[n] a).1 = x^[n] a.1 := by
          intro n; induction n generalizing a with
          | zero => rfl
          | succ n ih => simp [Function.iterate_succ_apply, f1, ih]
        constructor
        · rintro ⟨n, hn, h⟩; exact ⟨n, hn, by rw [← hiter, h]⟩
        · rintro ⟨n, hn, h⟩; exact ⟨n, hn, Subtype.ext (by rw [hiter, h])⟩
      have hper_f2 : ∀ a : X2, IsPeriodic f2 a ↔ IsPeriodic x a.1 := by
        intro a
        have hiter : ∀ n, (f2^[n] a).1 = x^[n] a.1 := by
          intro n; induction n generalizing a with
          | zero => rfl
          | succ n ih => simp [Function.iterate_succ_apply, f2, ih]
        constructor
        · rintro ⟨n, hn, h⟩; exact ⟨n, hn, by rw [← hiter, h]⟩
        · rintro ⟨n, hn, h⟩; exact ⟨n, hn, Subtype.ext (by rw [hiter, h])⟩
      have hper_B : ∀ w : (Fin p × X1) ⊕ (Fin p × X2),
          IsPeriodic B_fn w ↔ match w with
            | Sum.inl (_, a) => IsPeriodic x a.1
            | Sum.inr (_, b) => IsPeriodic x b.1 := by
        intro w
        cases w with
        | inl p1 =>
          have hiter : ∀ n, B_fn^[n] (Sum.inl p1) = Sum.inl ((Prod.map (cyc p) f1)^[n] p1) := by
            intro n; induction n generalizing p1 with
            | zero => rfl
            | succ n ih => simp [Function.iterate_succ_apply, B_fn, ih]
          constructor
          · rintro ⟨n, hn, h⟩
            rw [hiter, Sum.inl.injEq] at h
            exact (hper_f1 p1.2).mp ((isPeriodic_prod_iff p1.1 p1.2).mp ⟨n, hn, h⟩).2
          · intro hx1
            have hcp : IsPeriodic (cyc p) p1.1 := ⟨p, hp_prime.pos, (cyc_iterate_eq_self_iff p p p1.1).mpr dvd_rfl⟩
            obtain ⟨n, hn, h⟩ := (isPeriodic_prod_iff p1.1 p1.2).mpr ⟨hcp, (hper_f1 p1.2).mpr hx1⟩
            exact ⟨n, hn, by rw [hiter, h]⟩
        | inr p2 =>
          have hiter : ∀ n, B_fn^[n] (Sum.inr p2) = Sum.inr ((Prod.map id f2)^[n] p2) := by
            intro n; induction n generalizing p2 with
            | zero => rfl
            | succ n ih => simp [Function.iterate_succ_apply, B_fn, ih]
          constructor
          · rintro ⟨n, hn, h⟩
            rw [hiter, Sum.inr.injEq] at h
            exact (hper_f2 p2.2).mp ((isPeriodic_prod_iff p2.1 p2.2).mp ⟨n, hn, h⟩).2
          · intro hx2
            have hid : IsPeriodic (id : Fin p → Fin p) p2.1 := ⟨1, Nat.one_pos, rfl⟩
            obtain ⟨n, hn, h⟩ := (isPeriodic_prod_iff p2.1 p2.2).mpr ⟨hid, (hper_f2 p2.2).mpr hx2⟩
            exact ⟨n, hn, by rw [hiter, h]⟩
      let unpack : (Fin p × X1) ⊕ (Fin p × X2) ≃ Fin p × Fin k :=
        { toFun := fun w => match w with
            | Sum.inl (i, a) => (i, a.1)
            | Sum.inr (i, b) => (i, b.1)
          invFun := fun ⟨i, u⟩ => if h : SameComp x u x₀ then Sum.inl (i, ⟨u, h⟩) else Sum.inr (i, ⟨u, h⟩)
          left_inv := fun w => by cases w with
            | inl p1 => simp [p1.2.2]
            | inr p2 => simp [p2.2.2]
          right_inv := fun ⟨i, u⟩ => by by_cases h : SameComp x u x₀ <;> simp [h] }
      have hbij : (Finset.univ.filter (IsPeriodic B_fn)).card =
          ((Finset.univ : Finset (Fin p)) ×ˢ (Finset.univ.filter (IsPeriodic x))).card := by
        refine Finset.card_bij (fun w _ => unpack w) ?_ ?_ ?_
        · intro w hw
          rw [Finset.mem_filter] at hw
          rw [Finset.mem_product, Finset.mem_filter]
          cases w with
          | inl p1 => exact ⟨Finset.mem_univ _, Finset.mem_univ _, (hper_B _).mp hw.2⟩
          | inr p2 => exact ⟨Finset.mem_univ _, Finset.mem_univ _, (hper_B _).mp hw.2⟩
        · intro w₁ _ w₂ _ h; exact unpack.injective h
        · intro q hq
          rw [Finset.mem_product, Finset.mem_filter] at hq
          refine ⟨unpack.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, unpack.apply_symm_apply q⟩
          rw [hper_B]
          rcases q with ⟨i, u⟩
          dsimp [unpack]
          by_cases h : SameComp x u x₀ <;> simp [h, hq.2.2]
      rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hcard_x_pos : 0 < (Finset.univ.filter (IsPeriodic x)).card :=
      Finset.Nonempty.card_pos hper_nonempty
    have hcard_y : (Finset.univ.filter (IsPeriodic y)).card = p := by
      rw [hcard_prod, hcard_B] at hper_e
      exact Nat.eq_of_mul_eq_mul_left hcard_x_pos (by linarith)
    -- B_fn has a periodic point of period p * ℓ (from C_p × X1)
    have hB_big : ∃ w, IsPeriodic B_fn w ∧ per B_fn w = p * ℓ := by
      let w0 : (Fin p × X1) ⊕ (Fin p × X2) := Sum.inl (⟨0, hp_prime.pos⟩, ⟨x₀, sameComp_refl x x₀⟩)
      have hiter_f1 : ∀ n, (f1^[n] ⟨x₀, sameComp_refl x x₀⟩).1 = x^[n] x₀ := by
        intro n
        have h : ∀ (a : X1), (f1^[n] a).1 = x^[n] a.1 := by
          induction n with
          | zero => intro _; rfl
          | succ n ih => intro a; simp [Function.iterate_succ_apply, f1, ih]
        exact h _
      have hiter_w0 : ∀ n, B_fn^[n] w0 = Sum.inl ((cyc p)^[n] ⟨0, hp_prime.pos⟩, f1^[n] ⟨x₀, sameComp_refl x x₀⟩) := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => simp [Function.iterate_succ_apply', B_fn, ih]
      have hw0_per : IsPeriodic B_fn w0 := by
        refine ⟨p * ℓ, Nat.mul_pos hp_prime.pos hℓ_pos, ?_⟩
        rw [hiter_w0, show w0 = Sum.inl (⟨0, hp_prime.pos⟩, ⟨x₀, sameComp_refl x x₀⟩) from rfl,
          Sum.inl.injEq, Prod.mk.injEq]
        refine ⟨(cyc_iterate_eq_self_iff p (p * ℓ) _).mpr (dvd_mul_right p ℓ), Subtype.ext ?_⟩
        rw [hiter_f1, ← per_dvd_iff hx₀_per]
        exact dvd_mul_left ℓ p
      refine ⟨w0, hw0_per, ?_⟩
      apply Nat.dvd_antisymm
      · rw [per_dvd_iff hw0_per, hiter_w0,
          show w0 = Sum.inl (⟨0, hp_prime.pos⟩, ⟨x₀, sameComp_refl x x₀⟩) from rfl,
          Sum.inl.injEq, Prod.mk.injEq]
        refine ⟨(cyc_iterate_eq_self_iff p (p * ℓ) _).mpr (dvd_mul_right p ℓ), Subtype.ext ?_⟩
        rw [hiter_f1, ← per_dvd_iff hx₀_per]; exact dvd_mul_left ℓ p
      · have h1 := iterate_per hw0_per
        rw [hiter_w0, show w0 = Sum.inl (⟨0, hp_prime.pos⟩, ⟨x₀, sameComp_refl x x₀⟩) from rfl,
          Sum.inl.injEq, Prod.mk.injEq] at h1
        have hp_dvd : p ∣ per B_fn w0 := (cyc_iterate_eq_self_iff p _ _).mp h1.1
        have hℓ_dvd : ℓ ∣ per B_fn w0 := by
          rw [per_dvd_iff hx₀_per, ← hiter_f1]; exact congr_arg Subtype.val h1.2
        have hcop : Nat.Coprime p ℓ := hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hℓ_pos hp_gt_ℓ)
        exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd hℓ_dvd
    -- B_fn has a periodic point of period ≤ ℓ < p (from Fin p × X2)
    have hB_small : ∃ w, IsPeriodic B_fn w ∧ per B_fn w ≤ ℓ := by
      obtain ⟨b0⟩ := hX2_ne
      obtain ⟨r, hr⟩ := exists_periodic_iterate x b0.1
      have hnb : ¬ SameComp x (x^[r] b0.1) x₀ := by
        intro h
        apply b0.2
        exact sameComp_trans ⟨r, 0, rfl⟩ h
      let b1 : X2 := ⟨x^[r] b0.1, hnb⟩
      let w1 : (Fin p × X1) ⊕ (Fin p × X2) := Sum.inr (⟨0, hp_prime.pos⟩, b1)
      have hiter_f2 : ∀ n, (f2^[n] b1).1 = x^[n] b1.1 := by
        intro n
        have h : ∀ (a : X2), (f2^[n] a).1 = x^[n] a.1 := by
          induction n with
          | zero => intro _; rfl
          | succ n ih => intro a; simp [Function.iterate_succ_apply, f2, ih]
        exact h _
      have hiter_w1 : ∀ n, B_fn^[n] w1 = Sum.inr (⟨0, hp_prime.pos⟩, f2^[n] b1) := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => simp [Function.iterate_succ_apply', B_fn, ih]
      have hw1_per : IsPeriodic B_fn w1 := by
        refine ⟨per x b1.1, per_pos hr, ?_⟩
        rw [hiter_w1, show w1 = Sum.inr (⟨0, hp_prime.pos⟩, b1) from rfl,
          Sum.inr.injEq, Prod.mk.injEq]
        exact ⟨rfl, Subtype.ext (by rw [hiter_f2, iterate_per hr])⟩
      have hle : per B_fn w1 ≤ per x b1.1 := by
        apply Nat.sInf_le
        refine ⟨per_pos hr, ?_⟩
        rw [hiter_w1, show w1 = Sum.inr (⟨0, hp_prime.pos⟩, b1) from rfl,
          Sum.inr.injEq, Prod.mk.injEq]
        exact ⟨rfl, Subtype.ext (by rw [hiter_f2, iterate_per hr])⟩
      exact ⟨w1, hw1_per, le_trans hle (hℓ_max b1.1 hr)⟩
    -- Case split: does y have a periodic point of period p?
    by_cases hy_p : ∃ v : Fin m, IsPeriodic y v ∧ per y v = p
    · obtain ⟨v, hv, hvp⟩ := hy_p
      have hall_p : ∀ v' : Fin m, IsPeriodic y v' → per y v' = p :=
        fun v' hv' => (eq_per_of_card_eq y hv (by rw [hcard_y, hvp]) v' hv').trans hvp
      obtain ⟨w, hw, hwle⟩ := hB_small
      let z := e.symm w
      have hz_per : IsPeriodic (Prod.map x y) z :=
        (iso_per e he z).1.mpr (by simpa [z] using hw)
      have hz_per_eq : per (Prod.map x y) z = per B_fn w := by
        have := (iso_per e he z).2 hz_per
        simpa [z] using this.symm
      obtain ⟨hz1, hz2⟩ := (isPeriodic_prod_iff z.1 z.2).mp hz_per
      have hper_z : per (Prod.map x y) z = Nat.lcm (per x z.1) p := by
        rw [per_prod hz1 hz2, hall_p z.2 hz2]
      have hp_le : p ≤ per B_fn w := by
        rw [← hz_per_eq, hper_z]
        exact Nat.le_of_dvd (Nat.lcm_pos (per_pos hz1) hp_prime.pos) (Nat.dvd_lcm_right _ _)
      omega
    · obtain ⟨w, hw, hweq⟩ := hB_big
      let z := e.symm w
      have hz_per : IsPeriodic (Prod.map x y) z :=
        (iso_per e he z).1.mpr (by simpa [z] using hw)
      have hz_per_eq : per (Prod.map x y) z = per B_fn w := by
        have := (iso_per e he z).2 hz_per
        simpa [z] using this.symm
      obtain ⟨hz1, hz2⟩ := (isPeriodic_prod_iff z.1 z.2).mp hz_per
      have hy_le : per y z.2 ≤ p := by
        have := per_le_card_periodic y hz2
        omega
      have hy_lt : per y z.2 < p := by
        have hne : per y z.2 ≠ p := fun h => hy_p ⟨z.2, hz2, h⟩
        omega
      have hx_le : per x z.1 ≤ ℓ := hℓ_max z.1 hz1
      have hlcm_le : Nat.lcm (per x z.1) (per y z.2) ≤ per x z.1 * per y z.2 :=
        Nat.le_of_dvd (Nat.mul_pos (per_pos hz1) (per_pos hz2)) (Nat.lcm_dvd_mul _ _)
      have hmul_lt : per x z.1 * per y z.2 < ℓ * p := by
        calc
          per x z.1 * per y z.2 ≤ ℓ * per y z.2 := Nat.mul_le_mul_right _ hx_le
          _ < ℓ * p := Nat.mul_lt_mul_of_pos_left hy_lt hℓ_pos
      rw [per_prod hz1 hz2] at hz_per_eq
      rw [hweq] at hz_per_eq
      nlinarith

/-! ### Section 3 (Lemma 4): Every connected prime functional digraph has a fixed point -/

/-- `C_{p^α}` is irreducible: if `A × B ≅ C_{p^α}` then `|A| = 1` or `|B| = 1`. -/
private lemma cyc_prime_pow_irred {p α : ℕ} (hp : p.Prime) {U V : Type} [Fintype U] [Fintype V]
    {a : U → U} {b : V → V} (h : Iso (Prod.map a b) (cyc (p ^ α))) :
    Fintype.card U = 1 ∨ Fintype.card V = 1 := by
  haveI : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  rcases h with ⟨e, he⟩
  have hcard : Fintype.card U * Fintype.card V = p ^ α := by
    have := Fintype.card_congr e
    simpa [Fintype.card_prod, Fintype.card_fin] using this
  have hu_pos : 0 < Fintype.card U := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; rw [h0, zero_mul] at hcard
    exact pow_ne_zero α hp.ne_zero hcard.symm
  have hv_pos : 0 < Fintype.card V := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; rw [h0, mul_zero] at hcard
    exact pow_ne_zero α hp.ne_zero hcard.symm
  let z := e.symm ⟨0, pow_pos hp.pos α⟩
  have hz_per : IsPeriodic (Prod.map a b) z := by
    apply (iso_per e he z).1.mpr
    simp only [z, Equiv.apply_symm_apply]
    exact ⟨p ^ α, pow_pos hp.pos α, (cyc_iterate_eq_self_iff (p ^ α) (p ^ α) _).mpr dvd_rfl⟩
  have hz_per_eq : per (Prod.map a b) z = p ^ α := by
    have h1 := (iso_per e he z).2 hz_per
    simp only [z, Equiv.apply_symm_apply] at h1
    rw [← h1]
    apply Nat.dvd_antisymm
    · rw [per_dvd_iff ⟨p ^ α, pow_pos hp.pos α, (cyc_iterate_eq_self_iff (p ^ α) (p ^ α) _).mpr dvd_rfl⟩]
      exact (cyc_iterate_eq_self_iff (p ^ α) (p ^ α) _).mpr dvd_rfl
    · exact (cyc_iterate_eq_self_iff (p ^ α) _ _).mp
        (iterate_per ⟨p ^ α, pow_pos hp.pos α, (cyc_iterate_eq_self_iff (p ^ α) (p ^ α) _).mpr dvd_rfl⟩)
  obtain ⟨hz1, hz2⟩ := (isPeriodic_prod_iff z.1 z.2).mp hz_per
  rw [per_prod hz1 hz2] at hz_per_eq
  have hd1 : per a z.1 ∣ p ^ α := hz_per_eq ▸ Nat.dvd_lcm_left _ _
  have hd2 : per b z.2 ∣ p ^ α := hz_per_eq ▸ Nat.dvd_lcm_right _ _
  obtain ⟨i, hi, h1⟩ := (Nat.dvd_prime_pow hp).mp hd1
  obtain ⟨j, hj, h2⟩ := (Nat.dvd_prime_pow hp).mp hd2
  have hmax : max i j = α := by
    have hlcm : Nat.lcm (p ^ i) (p ^ j) = p ^ max i j := by
      rcases le_total i j with hij | hji
      · rw [max_eq_right hij, Nat.lcm_eq_right (Nat.pow_dvd_pow p hij)]
      · rw [max_eq_left hji, Nat.lcm_eq_left (Nat.pow_dvd_pow p hji)]
    rw [h1, h2, hlcm] at hz_per_eq
    exact Nat.pow_right_injective hp.two_le hz_per_eq
  classical
  have hleU : per a z.1 ≤ Fintype.card U :=
    (per_le_card_periodic a hz1).trans (Finset.card_le_univ _)
  have hleV : per b z.2 ≤ Fintype.card V :=
    (per_le_card_periodic b hz2).trans (Finset.card_le_univ _)
  rcases max_choice i j with hm | hm
  · have hiα : i = α := hm ▸ hmax
    rw [hiα] at h1
    have hU : p ^ α ≤ Fintype.card U := h1 ▸ hleU
    right; nlinarith
  · have hjα : j = α := hm ▸ hmax
    rw [hjα] at h2
    have hV : p ^ α ≤ Fintype.card V := h2 ▸ hleV
    left; nlinarith

/-- For a connected functional digraph `f : V → V` with cycle length `ℓ` and `n ∣ ℓ`,
`C_n × f ≅ Fin n × f` (with `id` on `Fin n`). -/
private lemma iso_cyc_mul_connected {V : Type} [Fintype V] (f : V → V)
    (hconn : ∀ u v : V, SameComp f u v) {v₀ : V} (hv₀ : IsPeriodic f v₀)
    {n : ℕ} [NeZero n] (hn : n ∣ per f v₀) :
    Iso (Prod.map (cyc n) f) (Prod.map (id : Fin n → Fin n) f) := by
  -- Every vertex v reaches v₀ in some number of steps; its distance mod n to v₀ is well-defined!
  have hreach : ∀ v : V, ∃ t : ℕ, f^[t] v = v₀ := by
    intro v
    obtain ⟨a, b, hab⟩ := hconn v v₀
    obtain ⟨m, hm, hmv₀⟩ := hv₀
    have hpow : ∀ r, f^[r * m] v₀ = v₀ := by
      intro r; induction r with
      | zero => simp
      | succ r ih => rw [Nat.succ_mul, Function.iterate_add_apply, hmv₀, ih]
    obtain ⟨r, hr⟩ : ∃ r, b ≤ r * m := ⟨b, Nat.le_mul_of_pos_right b hm⟩
    refine ⟨a + (r * m - b), ?_⟩
    rw [add_comm, Function.iterate_add_apply, hab, ← Function.iterate_add_apply,
      Nat.sub_add_cancel hr, hpow r]
  choose dist hdist using hreach
  have hdist_mod : ∀ v : V, (dist (f v) + 1) % n = dist v % n := by
    intro v
    have h1 : f^[dist (f v) + 1] v = v₀ := by
      rw [Function.iterate_succ_apply, hdist (f v)]
    have h2 : f^[dist v] v = v₀ := hdist v
    -- Compare dist (f v) + 1 and dist v modulo per f v₀
    rcases le_total (dist (f v) + 1) (dist v) with hle | hle
    · have hdvd : per f v₀ ∣ (dist v - (dist (f v) + 1)) := by
        rw [per_dvd_iff hv₀]
        calc
          f^[dist v - (dist (f v) + 1)] v₀
              = f^[dist v - (dist (f v) + 1)] (f^[dist (f v) + 1] v) := by rw [h1]
          _ = f^[dist v] v := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
          _ = v₀ := h2
      have hndvd : n ∣ (dist v - (dist (f v) + 1)) := dvd_trans hn hdvd
      rcases hndvd with ⟨q, hq⟩
      have heq : dist v = dist (f v) + 1 + n * q := by omega
      rw [heq, Nat.add_mul_mod_self_left]
    · have hdvd : per f v₀ ∣ (dist (f v) + 1 - dist v) := by
        rw [per_dvd_iff hv₀]
        calc
          f^[dist (f v) + 1 - dist v] v₀
              = f^[dist (f v) + 1 - dist v] (f^[dist v] v) := by rw [h2]
          _ = f^[dist (f v) + 1] v := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
          _ = v₀ := h1
      have hndvd : n ∣ (dist (f v) + 1 - dist v) := dvd_trans hn hdvd
      rcases hndvd with ⟨q, hq⟩
      have heq : dist (f v) + 1 = dist v + n * q := by omega
      rw [heq, Nat.add_mul_mod_self_left]
  let φ : V → Fin n := fun v => ⟨dist v % n, Nat.mod_lt _ (NeZero.pos n)⟩
  let e : Fin n × V ≃ Fin n × V :=
    { toFun := fun ⟨i, v⟩ => (i + φ v, v)
      invFun := fun ⟨i, v⟩ => (i - φ v, v)
      left_inv := fun ⟨i, v⟩ => by ext <;> simp
      right_inv := fun ⟨i, v⟩ => by ext <;> simp }
  refine ⟨e, fun ⟨i, v⟩ => ?_⟩
  ext
  · change (cyc n i + φ (f v)).val = (i + φ v).val
    cases n with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ n' =>
      have hcyc : cyc (n' + 1) i = i + 1 := by simp [cyc]
      rw [hcyc]
      have hφ : φ v = φ (f v) + 1 := by
        ext
        simp only [φ, Fin.val_add, Fin.val_one']
        rw [← hdist_mod v, Nat.add_mod]
      rw [hφ]; exact congr_arg Fin.val (by abel)
  · rfl

private lemma prime_has_fixed_point {k : ℕ} (hk : 0 < k) (x : Fin k → Fin k) (hprime : IsPrime x)
    (hconn : ∀ u v : Fin k, SameComp x u v) :
    ∃ χ : Fin k, x χ = χ := by
  obtain ⟨r, hr⟩ := exists_periodic_iterate x ⟨0, hk⟩
  set x₀ := x^[r] ⟨0, hk⟩
  set ℓ := per x x₀
  have hℓ_pos : 0 < ℓ := per_pos hr
  by_cases hℓ1 : ℓ = 1
  · refine ⟨x₀, ?_⟩
    have := iterate_per hr
    change x^[ℓ] x₀ = x₀ at this
    rwa [hℓ1, Function.iterate_one] at this
  · exfalso
    have hℓ_ge2 : 2 ≤ ℓ := by omega
    set p := ℓ.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ ℓ := Nat.minFac_dvd ℓ
    set α := ℓ.factorization p
    have hα_pos : 0 < α := Nat.Prime.factorization_pos_of_dvd hp (by omega) hp_dvd
    have hpα_dvd : p ^ α ∣ ℓ := Nat.ordProj_dvd ℓ p
    haveI : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
    haveI : NeZero (p ^ (α + 1)) := ⟨pow_ne_zero (α + 1) hp.ne_zero⟩
    have hp_not_dvd : ¬ p ^ (α + 1) ∣ ℓ := by
      intro h
      have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp h
      omega
    -- Subcase 1: x ≅ C_{p^α}
    by_cases hiso_c : Iso x (cyc (p ^ α))
    · -- C_{p^α} ∣ C_{p^(α+1)} × C_{p^(α+1)}, but C_{p^α} ∤ C_{p^(α+1)}
      have hdiv_sq : Divides x (Prod.map (cyc (p ^ (α + 1))) (cyc (p ^ (α + 1)))) := by
        -- C_{p^α} × (Fin p × C_{p^(α+1)}) ≅ Fin (p^(α+1)) × C_{p^(α+1)} ≅ C_{p^(α+1)} × C_{p^(α+1)}
        let Y_fn : Fin p × Fin (p ^ (α + 1)) → Fin p × Fin (p ^ (α + 1)) :=
          Prod.map (id : Fin p → Fin p) (cyc (p ^ (α + 1)))
        have hc_conn : ∀ u v : Fin (p ^ (α + 1)), SameComp (cyc (p ^ (α + 1))) u v := by
          intro u v
          refine ⟨(p ^ (α + 1) + v.val - u.val) % (p ^ (α + 1)), 0, ?_⟩
          rw [cyc_iterate, Function.iterate_zero_apply]
          ext
          simp only
          have : (u.val + (p ^ (α + 1) + v.val - u.val) % p ^ (α + 1)) % p ^ (α + 1) =
              (u.val + (p ^ (α + 1) + v.val - u.val)) % p ^ (α + 1) := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [this, show u.val + (p ^ (α + 1) + v.val - u.val) = p ^ (α + 1) + v.val by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt v.isLt]
        have hc_per : IsPeriodic (cyc (p ^ (α + 1))) ⟨0, pow_pos hp.pos (α + 1)⟩ :=
          ⟨p ^ (α + 1), pow_pos hp.pos (α + 1), (cyc_iterate_eq_self_iff _ _ _).mpr dvd_rfl⟩
        have hc_per_eq : per (cyc (p ^ (α + 1))) ⟨0, pow_pos hp.pos (α + 1)⟩ = p ^ (α + 1) := by
          apply Nat.dvd_antisymm
          · rw [per_dvd_iff hc_per]; exact (cyc_iterate_eq_self_iff _ _ _).mpr dvd_rfl
          · exact (cyc_iterate_eq_self_iff _ _ _).mp (iterate_per hc_per)
        have hstep1 : Iso (Prod.map (cyc (p ^ α)) (cyc (p ^ (α + 1))))
            (Prod.map (id : Fin (p ^ α) → Fin (p ^ α)) (cyc (p ^ (α + 1)))) :=
          iso_cyc_mul_connected (cyc (p ^ (α + 1))) hc_conn hc_per (by rw [hc_per_eq]; exact Nat.pow_dvd_pow p (Nat.le_succ α))
        have hstep2 : Iso (Prod.map (cyc (p ^ α)) Y_fn)
            (Prod.map (id : Fin (p ^ (α + 1)) → Fin (p ^ (α + 1))) (cyc (p ^ (α + 1)))) := by
          have ha : Iso (Prod.map (cyc (p ^ α)) Y_fn)
              (Prod.map (id : Fin p → Fin p) (Prod.map (cyc (p ^ α)) (cyc (p ^ (α + 1))))) :=
            ⟨{ toFun := fun ⟨a, b, c⟩ => (b, a, c)
               invFun := fun ⟨b, a, c⟩ => (a, b, c)
               left_inv := fun _ => rfl
               right_inv := fun _ => rfl }, fun _ => rfl⟩
          have hb : Iso (Prod.map (id : Fin p → Fin p) (Prod.map (cyc (p ^ α)) (cyc (p ^ (α + 1)))))
              (Prod.map (id : Fin p → Fin p) (Prod.map (id : Fin (p ^ α) → Fin (p ^ α)) (cyc (p ^ (α + 1))))) :=
            iso_prod (iso_refl _) hstep1
          let ep : Fin p × Fin (p ^ α) ≃ Fin (p ^ (α + 1)) :=
            (finProdFinEquiv).trans (finCongr (by rw [pow_succ']))
          have hc : Iso (Prod.map (id : Fin p → Fin p) (Prod.map (id : Fin (p ^ α) → Fin (p ^ α)) (cyc (p ^ (α + 1)))))
              (Prod.map (id : Fin (p ^ (α + 1)) → Fin (p ^ (α + 1))) (cyc (p ^ (α + 1)))) :=
            ⟨(Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr ep (Equiv.refl _)), fun _ => rfl⟩
          exact iso_trans ha (iso_trans hb hc)
        exact divides_of_fintype (iso_trans (iso_prod hiso_c (iso_refl Y_fn))
          (iso_trans hstep2 (iso_symm (iso_cyc_mul_cyc (p ^ (α + 1))))))
      rcases isPrime_elim hprime hdiv_sq with hdiv1 | hdiv1 <;> {
        rcases hdiv1 with ⟨m, y, hy⟩
        rcases cyc_prime_pow_irred hp hy with hk1 | hm1
        · simp only [Fintype.card_fin] at hk1
          rcases hiso_c with ⟨e, _⟩
          have hcard := Fintype.card_congr e
          simp only [Fintype.card_fin] at hcard
          have : 2 ≤ p ^ α := by
            calc 2 ≤ p := hp.two_le
              _ = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ α := Nat.pow_le_pow_right hp.pos hα_pos
          omega
        · simp only [Fintype.card_fin] at hm1
          rcases hy with ⟨e, _⟩
          have hcard := Fintype.card_congr e
          simp only [Fintype.card_prod, Fintype.card_fin, hm1, mul_one] at hcard
          rcases hiso_c with ⟨e2, _⟩
          have hcard2 := Fintype.card_congr e2
          simp only [Fintype.card_fin] at hcard2
          have : p ^ α < p ^ (α + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self α)
          omega
      }
    · -- Subcase 2: x ≇ C_{p^α}. Use X' = connected component of (0, x₀) in C_{p^(α+1)} × x!
      let CX := Prod.map (cyc (p ^ (α + 1))) x
      let z₀ : Fin (p ^ (α + 1)) × Fin k := (⟨0, pow_pos hp.pos (α + 1)⟩, x₀)
      let X' := {z : Fin (p ^ (α + 1)) × Fin k // SameComp CX z z₀}
      let f' : X' → X' := fun z => ⟨CX z.1, sameComp_trans (sameComp_symm (sameComp_step CX z.1)) z.2⟩
      -- Show C_{p^(α+1)} × x ≅ Fin (p^α) × f'
      have hreach_x : ∀ u : Fin k, ∃ t : ℕ, x^[t] u = x₀ := by
        intro u
        obtain ⟨a, b, hab⟩ := hconn u x₀
        have hpow : ∀ s, x^[s * ℓ] x₀ = x₀ := by
          intro s; induction s with
          | zero => simp
          | succ s ih => rw [Nat.succ_mul, Function.iterate_add_apply, iterate_per hr, ih]
        obtain ⟨s, hs⟩ : ∃ s, b ≤ s * ℓ := ⟨b, Nat.le_mul_of_pos_right b hℓ_pos⟩
        refine ⟨a + (s * ℓ - b), ?_⟩
        rw [add_comm, Function.iterate_add_apply, hab, ← Function.iterate_add_apply,
          Nat.sub_add_cancel hs, hpow s]
      choose dist hdist using hreach_x
      have hCX_iter : ∀ n (i : Fin (p ^ (α + 1))) (u : Fin k),
          CX^[n] (i, u) = ((cyc (p ^ (α + 1)))^[n] i, x^[n] u) := by
        intro n; induction n with
        | zero => intros; rfl
        | succ n ih => intro i u; simp [Function.iterate_succ_apply', CX, ih]
      -- SameComp CX (i, u) z₀ ↔ p^α ∣ (i + dist u) (i.e. (i + dist u) % p^α = 0)!
      have hmem_X' : ∀ (i : Fin (p ^ (α + 1))) (u : Fin k),
          SameComp CX (i, u) z₀ ↔ (i.val + dist u) % p ^ α = 0 := by
        intro i u
        constructor
        · rintro ⟨a, b, hab⟩
          rw [hCX_iter, hCX_iter, Prod.mk.injEq] at hab
          have h2 : x^[a] u = x^[b] x₀ := hab.2
          have hd1 : ∃ s, a + s = b + dist u ∨ b + dist u + s = a := by
            rcases le_total a (b + dist u) with h | h
            · exact ⟨b + dist u - a, Or.inl (by omega)⟩
            · exact ⟨a - (b + dist u), Or.inr (by omega)⟩
          -- x^[a] u = x^[b] x₀ and x^[dist u] u = x₀ implies ℓ ∣ (a - (b + dist u)) mod ℓ
          have hmod_ℓ : a % ℓ = (b + dist u) % ℓ := by
            rcases le_total a (dist u) with hle | hle
            · have heq : x^[dist u - a] (x^[b] x₀) = x₀ := by
                rw [← h2, ← Function.iterate_add_apply, Nat.sub_add_cancel hle, hdist u]
              rw [← Function.iterate_add_apply] at heq
              have hdvd : ℓ ∣ (dist u - a + b) := (per_dvd_iff hr _).mpr heq
              rcases hdvd with ⟨q, hq⟩
              have : b + dist u = a + ℓ * q := by omega
              rw [this, Nat.add_mul_mod_self_left]
            · have heq : x^[a - dist u] x₀ = x^[b] x₀ := by
                calc x^[a - dist u] x₀ = x^[a - dist u] (x^[dist u] u) := by rw [hdist u]
                  _ = x^[a] u := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
                  _ = x^[b] x₀ := h2
              rcases le_total (a - dist u) b with hle2 | hle2
              · have hdvd : ℓ ∣ (b - (a - dist u)) := by
                  have hper_b := per_iterate hr (a - dist u)
                  have hd : per x (x^[a - dist u] x₀) ∣ (b - (a - dist u)) := by
                    rw [per_dvd_iff (isPeriodic_iterate hr _), ← Function.iterate_add_apply,
                      Nat.sub_add_cancel hle2, heq]
                  rwa [hper_b] at hd
                rcases hdvd with ⟨q, hq⟩
                have : b + dist u = a + ℓ * q := by omega
                rw [this, Nat.add_mul_mod_self_left]
              · have hdvd : ℓ ∣ (a - dist u - b) := by
                  have hper_b := per_iterate hr b
                  have hd : per x (x^[b] x₀) ∣ (a - dist u - b) := by
                    rw [per_dvd_iff (isPeriodic_iterate hr _), ← Function.iterate_add_apply,
                      Nat.sub_add_cancel hle2, heq.symm]
                  rwa [hper_b] at hd
                rcases hdvd with ⟨q, hq⟩
                have : a = b + dist u + ℓ * q := by omega
                rw [this, Nat.add_mul_mod_self_left]
          have hmod_pα : a % p ^ α = (b + dist u) % p ^ α := by
            rw [← Nat.mod_mod_of_dvd a hpα_dvd, ← Nat.mod_mod_of_dvd (b + dist u) hpα_dvd, hmod_ℓ]
          have h1 := hab.1
          rw [cyc_iterate, cyc_iterate, Fin.ext_iff] at h1
          simp only [zero_add] at h1
          have h1_pα : (i.val + a) % p ^ α = b % p ^ α := by
            have hd : p ^ α ∣ p ^ (α + 1) := Nat.pow_dvd_pow p (Nat.le_succ α)
            rw [← Nat.mod_mod_of_dvd (i.val + a) hd, ← Nat.mod_mod_of_dvd b hd, h1]
          have hcomb : (i.val + (b + dist u)) % p ^ α = b % p ^ α := by
            rw [Nat.add_mod, ← hmod_pα, ← Nat.add_mod, h1_pα]
          have hmod_eq : i.val + dist u + b ≡ 0 + b [MOD p ^ α] := by
            change (i.val + dist u + b) % p ^ α = (0 + b) % p ^ α
            rw [show i.val + dist u + b = i.val + (b + dist u) by omega, zero_add, hcomb]
          exact Nat.ModEq.add_right_cancel' b hmod_eq
        · intro hdiv
          -- Choose a = dist u + q * ℓ, b = i.val + a so that (i + a) ≡ b (mod p^(α+1)) and x^[a] u = x^[b] x₀
          -- We need ℓ ∣ (b - dist u) = i + dist u + q * ℓ - dist u = i + q * ℓ? No:
          -- We want a = dist u, and b = i.val + dist u (mod p^(α+1)) with ℓ ∣ b!
          -- Since p^α ∣ (i.val + dist u), write i.val + dist u = p^α * r.
          -- Since gcd(p, ℓ / p^α) = 1, solve (ℓ / p^α) * t ≡ r (mod p), wait: we just need b ≡ i.val + dist u (mod p^(α+1)) and ℓ ∣ b!
          -- Wait: p^α ∣ (i.val + dist u) AND gcd(p^(α+1), ℓ) = p^α, so by Bezout there exist s, t with s * p^(α+1) + t * ℓ = i.val + dist u (in ℤ)!
          -- Even simpler: pick m₁, m₂ ∈ ℕ with m₁ * ℓ ≡ i.val + dist u (mod p^(α+1))?
          -- Yes! Write ℓ = p^α * q with Coprime q p. Since p^α ∣ (i.val + dist u), let r = (i.val + dist u) / p^α.
          -- Pick t : ℕ with q * t ≡ r (mod p) (exists since Coprime q p!). Then (q * t) * p^α ≡ r * p^α = i.val + dist u (mod p^(α+1))!
          -- Wait: (q * t) * p^α = t * ℓ!!
          have hq_def : p ^ α * (ℓ / p ^ α) = ℓ := Nat.mul_div_cancel' hpα_dvd
          set q := ℓ / p ^ α
          have hcop : Nat.Coprime q p := by
            rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
            intro hd
            apply hp_not_dvd
            rcases hd with ⟨c, hc⟩
            refine ⟨c, ?_⟩
            calc ℓ = p ^ α * q := hq_def.symm
              _ = p ^ α * (p * c) := by rw [hc]
              _ = p ^ (α + 1) * c := by rw [pow_succ]; ring
          set r := (i.val + dist u) / p ^ α
          have hr_eq : p ^ α * r = i.val + dist u :=
            Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)
          -- Solve q * t ≡ r [MOD p] using ZMod p (since p is prime, q ≠ 0 in ZMod p)
          haveI : Fact p.Prime := ⟨hp⟩
          have hq_ne : (q : ZMod p) ≠ 0 := by
            intro h0
            have : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
            exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd this dvd_rfl)
          let t := ((q : ZMod p)⁻¹ * (r : ZMod p)).val
          have hqt_mod : (q * t) % p = r % p := by
            have hz : ((q * t : ℕ) : ZMod p) = (r : ZMod p) := by
              simp [t, mul_inv_cancel_left₀ hq_ne]
            exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp hz
          have htl_mod : (t * ℓ) % p ^ (α + 1) = (i.val + dist u) % p ^ (α + 1) := by
            have h1 : t * ℓ = p ^ α * (q * t) := by rw [← hq_def]; ring
            rw [h1, ← hr_eq, pow_succ, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hqt_mod]
          refine ⟨dist u, t * ℓ, ?_⟩
          rw [hCX_iter, hCX_iter, Prod.mk.injEq]
          refine ⟨?_, ?_⟩
          · rw [cyc_iterate, cyc_iterate, Fin.ext_iff]
            simp only [zero_add, htl_mod]
          · rw [hdist u, eq_comm, ← per_dvd_iff hr]
            exact dvd_mul_left ℓ t
      -- Now C_{p^(α+1)} × x ≅ Fin (p^α) × f' via (i, u) ↦ (i + dist u mod p^α, (i - (i + dist u mod p^α), u))!
      have hiso_CX : Iso CX (Prod.map (id : Fin (p ^ α) → Fin (p ^ α)) f') := by
        let shift : Fin (p ^ (α + 1)) → Fin (p ^ α) → Fin (p ^ (α + 1)) := fun i c =>
          ⟨(i.val + p ^ (α + 1) - c.val) % p ^ (α + 1), Nat.mod_lt _ (pow_pos hp.pos (α + 1))⟩
        have hc_lt : ∀ c : Fin (p ^ α), c.val < p ^ (α + 1) := fun c =>
          lt_trans c.isLt (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self α))
        have hshift_mod : ∀ (i : Fin (p ^ (α + 1))) (u : Fin k),
            ((shift i ⟨(i.val + dist u) % p ^ α, Nat.mod_lt _ (pow_pos hp.pos α)⟩).val + dist u) % p ^ α = 0 := by
          intro i u
          set c := (i.val + dist u) % p ^ α
          have hclt : c < p ^ (α + 1) := lt_trans (Nat.mod_lt _ (pow_pos hp.pos α))
            (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self α))
          have hd : p ^ α ∣ p ^ (α + 1) := Nat.pow_dvd_pow p (Nat.le_succ α)
          dsimp only [shift]
          rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hd, ← Nat.add_mod]
          have heq : i.val + p ^ (α + 1) - c + dist u = p ^ (α + 1) + (i.val + dist u - c) := by
            have : c ≤ i.val + dist u := Nat.mod_le _ _
            omega
          rw [heq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod]
          have : p ^ α ∣ (i.val + dist u - c) := by
            have := Nat.div_add_mod (i.val + dist u) (p ^ α)
            exact ⟨(i.val + dist u) / p ^ α, by omega⟩
          exact Nat.mod_eq_zero_of_dvd this
        let e : (Fin (p ^ (α + 1)) × Fin k) ≃ (Fin (p ^ α) × X') :=
          { toFun := fun ⟨i, u⟩ =>
              let c : Fin (p ^ α) := ⟨(i.val + dist u) % p ^ α, Nat.mod_lt _ (pow_pos hp.pos α)⟩
              (c, ⟨(shift i c, u), (hmem_X' _ u).mpr (hshift_mod i u)⟩)
            invFun := fun ⟨c, ⟨⟨j, u⟩, _⟩⟩ =>
              (⟨(j.val + c.val) % p ^ (α + 1), Nat.mod_lt _ (pow_pos hp.pos (α + 1))⟩, u)
            left_inv := fun ⟨i, u⟩ => by
              ext
              · simp only [shift]
                set c := (i.val + dist u) % p ^ α
                have hclt : c < p ^ (α + 1) := lt_trans (Nat.mod_lt _ (pow_pos hp.pos α))
                  (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self α))
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                have : i.val + p ^ (α + 1) - c + c = i.val + p ^ (α + 1) := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
              · rfl
            right_inv := fun ⟨c, ⟨⟨j, u⟩, hj⟩⟩ => by
              have hj0 : (j.val + dist u) % p ^ α = 0 := (hmem_X' j u).mp hj
              have hd : p ^ α ∣ p ^ (α + 1) := Nat.pow_dvd_pow p (Nat.le_succ α)
              have hc_eq : ((j.val + c.val) % p ^ (α + 1) + dist u) % p ^ α = c.val := by
                rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hd, ← Nat.add_mod,
                  show j.val + c.val + dist u = (j.val + dist u) + c.val by omega,
                  Nat.add_mod, hj0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt c.isLt]
              apply Prod.ext
              · exact Fin.ext hc_eq
              · apply Subtype.ext
                apply Prod.ext
                · ext
                  dsimp only [shift]
                  rw [hc_eq]
                  have hclt := hc_lt c
                  have h1 : ((j.val + c.val) % p ^ (α + 1) + p ^ (α + 1) - c.val) % p ^ (α + 1) =
                      ((j.val + c.val) + p ^ (α + 1) - c.val) % p ^ (α + 1) := by
                    have hmod_le : (j.val + c.val) % p ^ (α + 1) + p ^ (α + 1) - c.val + c.val =
                        (j.val + c.val) % p ^ (α + 1) + p ^ (α + 1) :=
                      Nat.sub_add_cancel (le_trans (le_of_lt hclt) (Nat.le_add_left _ _))
                    have h2 : ((j.val + c.val) % p ^ (α + 1) + p ^ (α + 1) - c.val + c.val) % p ^ (α + 1) =
                        ((j.val + c.val) + p ^ (α + 1) - c.val + c.val) % p ^ (α + 1) := by
                      rw [hmod_le, show j.val + c.val + p ^ (α + 1) - c.val + c.val =
                        j.val + c.val + p ^ (α + 1) by omega, Nat.add_mod_right, Nat.add_mod_right,
                        Nat.mod_mod]
                    simpa [Nat.ModEq] using Nat.ModEq.add_right_cancel' c.val h2
                  rw [h1, show j.val + c.val + p ^ (α + 1) - c.val = j.val + p ^ (α + 1) by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
                · rfl }
        refine ⟨e, fun ⟨i, u⟩ => ?_⟩
        have hdist_u : (dist (x u) + 1) % p ^ α = dist u % p ^ α := by
          -- dist (x u) + 1 ≡ dist u (mod ℓ), hence mod p^α
          have h1 : x^[dist (x u) + 1] u = x₀ := by rw [Function.iterate_succ_apply, hdist (x u)]
          have h2 : x^[dist u] u = x₀ := hdist u
          have hmod_ℓ : (dist (x u) + 1) % ℓ = dist u % ℓ := by
            rcases le_total (dist (x u) + 1) (dist u) with hle | hle
            · have hdvd : ℓ ∣ (dist u - (dist (x u) + 1)) := by
                rw [per_dvd_iff hr]
                calc x^[dist u - (dist (x u) + 1)] x₀
                    = x^[dist u - (dist (x u) + 1)] (x^[dist (x u) + 1] u) := by rw [h1]
                  _ = x^[dist u] u := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
                  _ = x₀ := h2
              rcases hdvd with ⟨q, hq⟩
              rw [show dist u = dist (x u) + 1 + ℓ * q by omega, Nat.add_mul_mod_self_left]
            · have hdvd : ℓ ∣ (dist (x u) + 1 - dist u) := by
                rw [per_dvd_iff hr]
                calc x^[dist (x u) + 1 - dist u] x₀
                    = x^[dist (x u) + 1 - dist u] (x^[dist u] u) := by rw [h2]
                  _ = x^[dist (x u) + 1] u := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
                  _ = x₀ := h1
              rcases hdvd with ⟨q, hq⟩
              rw [show dist (x u) + 1 = dist u + ℓ * q by omega, Nat.add_mul_mod_self_left]
          rw [← Nat.mod_mod_of_dvd _ hpα_dvd, ← Nat.mod_mod_of_dvd (dist u) hpα_dvd, hmod_ℓ]
        have hcyc_val : ∀ j : Fin (p ^ (α + 1)), (cyc (p ^ (α + 1)) j).val = (j.val + 1) % p ^ (α + 1) := by
          intro j
          have := cyc_iterate (p ^ (α + 1)) 1 j
          rw [Function.iterate_one] at this
          exact congr_arg Fin.val this
        have hc_inv : ((cyc (p ^ (α + 1)) i).val + dist (x u)) % p ^ α = (i.val + dist u) % p ^ α := by
          have hd : p ^ α ∣ p ^ (α + 1) := Nat.pow_dvd_pow p (Nat.le_succ α)
          rw [hcyc_val, Nat.add_mod, Nat.mod_mod_of_dvd _ hd, ← Nat.add_mod,
            show i.val + 1 + dist (x u) = i.val + (dist (x u) + 1) by omega,
            Nat.add_mod, hdist_u, ← Nat.add_mod]
        apply Prod.ext
        · exact Fin.ext hc_inv
        · apply Subtype.ext
          apply Prod.ext
          · ext
            dsimp only [e, f', CX, shift, Prod.map, Equiv.coe_fn_mk, id_eq]
            rw [hc_inv, hcyc_val, hcyc_val]
            set c := (i.val + dist u) % p ^ α
            have hclt : c < p ^ (α + 1) := lt_trans (Nat.mod_lt _ (pow_pos hp.pos α))
              (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self α))
            have h1 : ((i.val + 1) % p ^ (α + 1) + p ^ (α + 1) - c + c) % p ^ (α + 1) =
                ((i.val + p ^ (α + 1) - c) % p ^ (α + 1) + 1 + c) % p ^ (α + 1) := by
              have hsub1 : (i.val + 1) % p ^ (α + 1) + p ^ (α + 1) - c + c =
                  (i.val + 1) % p ^ (α + 1) + p ^ (α + 1) :=
                Nat.sub_add_cancel (le_trans (le_of_lt hclt) (Nat.le_add_left _ _))
              have hsub2 : i.val + p ^ (α + 1) - c + (c + 1) = (i.val + 1) + p ^ (α + 1) := by
                have := Nat.sub_add_cancel (le_trans (le_of_lt hclt) (Nat.le_add_left (p ^ (α + 1)) i.val))
                omega
              rw [hsub1, Nat.add_mod_right, Nat.mod_mod]
              rw [show (i.val + p ^ (α + 1) - c) % p ^ (α + 1) + 1 + c =
                (i.val + p ^ (α + 1) - c) % p ^ (α + 1) + (c + 1) by omega]
              conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              rw [hsub2, Nat.add_mod_right]
            simpa [Nat.ModEq] using Nat.ModEq.add_right_cancel' c h1
          · rfl
      -- f' is connected with periodic vertex z₀' of period p * ℓ
      let z₀' : X' := ⟨z₀, sameComp_refl CX z₀⟩
      have hf'_conn : ∀ u v : X', SameComp f' u v := by
        intro u v
        have hiter : ∀ n (a : X'), (f'^[n] a).1 = CX^[n] a.1 := by
          intro n; induction n with
          | zero => intro _; rfl
          | succ n ih => intro a; simp [Function.iterate_succ_apply, f', ih]
        obtain ⟨a, b, hab⟩ := sameComp_trans u.2 (sameComp_symm v.2)
        exact ⟨a, b, Subtype.ext (by rw [hiter, hiter, hab])⟩
      have hz₀'_per : IsPeriodic f' z₀' := by
        have hiter : ∀ n, (f'^[n] z₀').1 = CX^[n] z₀ := by
          intro n
          have h : ∀ (a : X'), (f'^[n] a).1 = CX^[n] a.1 := by
            induction n with
            | zero => intro _; rfl
            | succ n ih => intro a; simp [Function.iterate_succ_apply, f', ih]
          exact h _
        refine ⟨p * ℓ, Nat.mul_pos hp.pos hℓ_pos, Subtype.ext ?_⟩
        rw [hiter, hCX_iter, Prod.mk.injEq]
        refine ⟨(cyc_iterate_eq_self_iff (p ^ (α + 1)) (p * ℓ) _).mpr ?_, ?_⟩
        · rw [pow_succ']; exact Nat.mul_dvd_mul_left p hpα_dvd
        · rw [← per_dvd_iff hr]; exact dvd_mul_left ℓ p
      have hz₀'_per_eq : per f' z₀' = p * ℓ := by
        have hiter : ∀ n, (f'^[n] z₀').1 = CX^[n] z₀ := by
          intro n
          have h : ∀ (a : X'), (f'^[n] a).1 = CX^[n] a.1 := by
            induction n with
            | zero => intro _; rfl
            | succ n ih => intro a; simp [Function.iterate_succ_apply, f', ih]
          exact h _
        apply Nat.dvd_antisymm
        · rw [per_dvd_iff hz₀'_per]; apply Subtype.ext
          rw [hiter, hCX_iter, Prod.mk.injEq]
          refine ⟨(cyc_iterate_eq_self_iff _ _ _).mpr (by rw [pow_succ']; exact Nat.mul_dvd_mul_left p hpα_dvd), ?_⟩
          rw [← per_dvd_iff hr]; exact dvd_mul_left ℓ p
        · have h1 := congr_arg Subtype.val (iterate_per hz₀'_per)
          rw [hiter, hCX_iter, Prod.mk.injEq] at h1
          have hd1 : p ^ (α + 1) ∣ per f' z₀' := (cyc_iterate_eq_self_iff _ _ _).mp h1.1
          have hd2 : ℓ ∣ per f' z₀' := (per_dvd_iff hr _).mpr h1.2
          have hlcm : Nat.lcm (p ^ (α + 1)) ℓ ∣ per f' z₀' := Nat.lcm_dvd hd1 hd2
          have hlcm_eq : Nat.lcm (p ^ (α + 1)) ℓ = p * ℓ := by
            have hq_def : p ^ α * (ℓ / p ^ α) = ℓ := Nat.mul_div_cancel' hpα_dvd
            have hcop : Nat.Coprime p (ℓ / p ^ α) := by
              rw [hp.coprime_iff_not_dvd]
              intro hd
              apply hp_not_dvd
              rcases hd with ⟨c, hc⟩
              exact ⟨c, by rw [← hq_def, hc, pow_succ]; ring⟩
            have hgcd : Nat.gcd (p ^ (α + 1)) ℓ = p ^ α := by
              rw [← hq_def, pow_succ, Nat.gcd_mul_left,
                Nat.Coprime.gcd_eq_one hcop, mul_one]
            have hprod := Nat.gcd_mul_lcm (p ^ (α + 1)) ℓ
            rw [hgcd] at hprod
            have : p ^ α * (p * ℓ) = p ^ (α + 1) * ℓ := by rw [pow_succ']; ring
            exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos α) (by linarith)
          rwa [hlcm_eq] at hlcm
      -- Therefore C_{p^α} × f' ≅ Fin (p^α) × f' ≅ C_{p^(α+1)} × x ≅ x × C_{p^(α+1)}!
      classical
      have hdiv_AB : Divides x (Prod.map (cyc (p ^ α)) f') := by
        have h1 : Iso (Prod.map x (cyc (p ^ (α + 1)))) CX := ⟨Equiv.prodComm _ _, fun _ => rfl⟩
        have h2 : Iso (Prod.map (cyc (p ^ α)) f') (Prod.map (id : Fin (p ^ α) → Fin (p ^ α)) f') :=
          iso_cyc_mul_connected f' hf'_conn hz₀'_per
            (by rw [hz₀'_per_eq]; exact dvd_mul_of_dvd_right hpα_dvd p)
        exact divides_of_fintype (iso_trans h1 (iso_trans hiso_CX (iso_symm h2)))
      rcases isPrime_elim hprime hdiv_AB with hdivA | hdivB
      · -- x ∣ C_{p^α} contradicts x ≇ C_1 and x ≇ C_{p^α}
        rcases hdivA with ⟨m, y, hy⟩
        rcases cyc_prime_pow_irred hp hy with hk1 | hm1
        · simp only [Fintype.card_fin] at hk1
          apply hprime.1
          let e : Fin k ≃ Unit :=
            { toFun := fun _ => ()
              invFun := fun _ => ⟨0, hk⟩
              left_inv := fun u => by ext; omega
              right_inv := fun _ => rfl }
          exact ⟨e, fun _ => rfl⟩
        · simp only [Fintype.card_fin] at hm1
          apply hiso_c
          have hy1 : Iso y (id : Unit → Unit) :=
            ⟨{ toFun := fun _ => ()
               invFun := fun _ => ⟨0, by omega⟩
               left_inv := fun u => by ext; omega
               right_inv := fun _ => rfl }, fun _ => rfl⟩
          have h1 : Iso x (Prod.map x (id : Unit → Unit)) :=
            ⟨(Equiv.prodPUnit _).symm, fun _ => rfl⟩
          exact iso_trans h1 (iso_trans (iso_prod (iso_refl x) (iso_symm hy1)) hy)
      · -- x ∣ f' is impossible: |X'| = p * k forces |Y| = p, and every periodic point of x × y has period ≠ p * ℓ!
        rcases hdivB with ⟨m, y, ⟨e, he⟩⟩
        have hcard_X' : Fintype.card X' = p * k := by
          rcases hiso_CX with ⟨eCX, _⟩
          have h1 := Fintype.card_congr eCX
          simp only [Fintype.card_prod, Fintype.card_fin] at h1
          have h2 : p ^ (α + 1) * k = p ^ α * (p * k) := by rw [pow_succ]; ring
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos α) (by linarith)
        have hm_eq : m = p := by
          have h1 := Fintype.card_congr e
          simp only [Fintype.card_prod, Fintype.card_fin, hcard_X'] at h1
          exact Nat.eq_of_mul_eq_mul_left hk (by linarith)
        let z := e.symm z₀'
        have hz_per : IsPeriodic (Prod.map x y) z :=
          (iso_per e he z).1.mpr (by simpa [z] using hz₀'_per)
        have hz_per_eq : per (Prod.map x y) z = p * ℓ := by
          have := (iso_per e he z).2 hz_per
          simpa [z, hz₀'_per_eq] using this.symm
        obtain ⟨hz1, hz2⟩ := (isPeriodic_prod_iff z.1 z.2).mp hz_per
        have hper_x : per x z.1 = ℓ := sameComp_periodic_eq_per hz1 hr (hconn z.1 x₀)
        classical
        have hper_y_le : per y z.2 ≤ p := by
          have := (per_le_card_periodic y hz2).trans (Finset.card_le_univ _)
          simpa [hm_eq] using this
        rw [per_prod hz1 hz2, hper_x] at hz_per_eq
        -- Since p ∣ ℓ and per y z.2 ≤ p:
        -- If per y z.2 = p, lcm(ℓ, p) = ℓ < p * ℓ.
        -- If per y z.2 < p, lcm(ℓ, per y z.2) ≤ ℓ * per y z.2 < ℓ * p = p * ℓ.
        rcases eq_or_lt_of_le hper_y_le with hyp | hyp
        · rw [hyp, Nat.lcm_eq_left hp_dvd] at hz_per_eq
          have : ℓ < p * ℓ := lt_mul_of_one_lt_left hℓ_pos hp.one_lt
          omega
        · have hlcm_le : Nat.lcm ℓ (per y z.2) ≤ ℓ * per y z.2 :=
            Nat.le_of_dvd (Nat.mul_pos hℓ_pos (per_pos hz2)) (Nat.lcm_dvd_mul _ _)
          have hlt : ℓ * per y z.2 < ℓ * p := Nat.mul_lt_mul_of_pos_left hyp hℓ_pos
          nlinarith

/-! ### Section 4 (Lemma 5): No connected fixed-point functional digraph `X ≇ C_1` is prime -/

private lemma not_prime_fixed_point {k : ℕ} (hk : 0 < k) (x : Fin k → Fin k)
    (hconn : ∀ u v : Fin k, SameComp x u v) {χ : Fin k} (hχ : x χ = χ) :
    ¬ IsPrime x := by
  intro hprime
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    apply hprime.1
    exact ⟨{ toFun := fun _ => ()
             invFun := fun _ => ⟨0, hk⟩
             left_inv := fun u => by ext; omega
             right_inv := fun _ => rfl }, fun _ => rfl⟩
  -- Every vertex reaches χ in finitely many steps
  have hreach : ∀ u : Fin k, ∃ n : ℕ, x^[n] u = χ := by
    intro u
    obtain ⟨a, b, hab⟩ := hconn u χ
    have hχ_iter : ∀ n, x^[n] χ = χ := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, hχ]
    rw [hχ_iter] at hab
    exact ⟨a, hab⟩
  -- Depth d_X(u) = least n with x^[n] u = χ
  let dep : Fin k → ℕ := fun u => sInf {n : ℕ | x^[n] u = χ}
  have hdep_spec : ∀ u : Fin k, x^[dep u] u = χ := fun u => Nat.sInf_mem (hreach u)
  have hdep_le : ∀ u n, x^[n] u = χ → dep u ≤ n := fun u n h => Nat.sInf_le h
  have hdep_zero_iff : ∀ u : Fin k, dep u = 0 ↔ u = χ := by
    intro u
    constructor
    · intro h0; have := hdep_spec u; rwa [h0, Function.iterate_zero_apply] at this
    · rintro rfl; exact Nat.eq_zero_of_le_zero (hdep_le _ 0 rfl)
  have hdep_step : ∀ u : Fin k, dep (x u) = dep u - 1 := by
    intro u
    by_cases hu : u = χ
    · subst hu; rw [hχ, (hdep_zero_iff _).mpr rfl]
    · have hpos : 0 < dep u := Nat.pos_of_ne_zero (fun h => hu ((hdep_zero_iff u).mp h))
      apply le_antisymm
      · apply hdep_le
        have := hdep_spec u
        rw [show dep u = (dep u - 1) + 1 by omega, Function.iterate_succ_apply] at this
        exact this
      · have h1 : x^[dep (x u) + 1] u = χ := by
          rw [Function.iterate_succ_apply, hdep_spec (x u)]
        have := hdep_le u (dep (x u) + 1) h1
        omega
  have hiter_ge_dep : ∀ u n, dep u ≤ n → x^[n] u = χ := by
    intro u n hle
    have hχ_iter : ∀ m, x^[m] χ = χ := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, hχ]
    rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply, hdep_spec u, hχ_iter]
  -- Maximum depth d = max_u dep u ≥ 1
  obtain ⟨x_max, _, hx_max⟩ := Finset.exists_max_image Finset.univ dep (Finset.univ_nonempty_iff.mpr ⟨χ⟩)
  set d := dep x_max
  have hdep_le_d : ∀ u : Fin k, dep u ≤ d := fun u => hx_max u (Finset.mem_univ u)
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have hall : ∀ u : Fin k, u = χ := fun u => (hdep_zero_iff u).mp (Nat.eq_zero_of_le_zero (hd0 ▸ hdep_le_d u))
    have h0ne : (⟨0, hk⟩ : Fin k) ≠ ⟨1, by omega⟩ := by intro h; simp at h
    exact h0ne (by rw [hall ⟨0, hk⟩, hall ⟨1, by omega⟩])
  -- Define P on Fin (d + 1): P i = i - 1
  let P : Fin (d + 1) → Fin (d + 1) := fun i => ⟨i.val - 1, by omega⟩
  -- Define A on Option (Fin k × Fin (d + 1)): A (some (u, i)) = some (x u, P i), A none = some (χ, d - 1)
  let A_fn : Option (Fin k × Fin (d + 1)) → Option (Fin k × Fin (d + 1))
    | some (u, i) => some (x u, P i)
    | none => some (χ, ⟨d - 1, by omega⟩)
  -- Define Xhat on Option (Fin k): some u ↦ some (x u), none (the new vertex t) ↦ some x_max
  let Xhat : Option (Fin k) → Option (Fin k)
    | some u => some (x u)
    | none => some x_max
  let depHat : Option (Fin k) → ℕ
    | some u => dep u
    | none => d + 1
  have hdepHat_step : ∀ u : Option (Fin k), depHat (Xhat u) = depHat u - 1 := by
    intro u; cases u with
    | some u => exact hdep_step u
    | none => simp [Xhat, depHat, d]
  -- Define V_j = {u : Option (Fin k) // depHat u ≤ j.val + 1} for j : Fin (d + 1)
  let V : Fin (d + 1) → Type := fun j => {u : Option (Fin k) // depHat u ≤ j.val + 1}
  -- Note: for j < d, u ∈ V j must be `some _` (since depHat none = d + 1 > j + 1)
  have hV_isSome : ∀ (j : Fin (d + 1)), j.val < d → ∀ u : V j, ∃ w : Fin k, u.1 = some w := by
    intro j hj u
    cases hu : u.1 with
    | some w => exact ⟨w, rfl⟩
    | none =>
      have := u.2; rw [hu] at this; dsimp [depHat] at this; omega
  -- Define B on (j : Fin (d + 1)) → V j
  let BType := (j : Fin (d + 1)) → V j
  let B_fn : BType → BType := fun b j =>
    if h : j.val < d then
      ⟨Xhat (b ⟨j.val + 1, by omega⟩).1, by
        rw [hdepHat_step]
        have := (b ⟨j.val + 1, by omega⟩).2
        dsimp at this
        omega⟩
    else
      ⟨none, by simp [depHat]; omega⟩
  -- Helper: getB b i ∈ Fin k for i : Fin (d + 1) (with getB b 0 = χ, getB b (j+1) = (b j).val)
  let getB : BType → Fin (d + 1) → Fin k := fun b i =>
    if h : i.val = 0 then χ
    else match (b ⟨i.val - 1, by omega⟩).1 with
      | some w => w
      | none => χ
  have hgetB_some : ∀ (b : BType) (i : Fin (d + 1)), 0 < i.val →
      (b ⟨i.val - 1, by omega⟩).1 = some (getB b i) := by
    intro b i hi
    have hlt : i.val - 1 < d := by omega
    obtain ⟨w, hw⟩ := hV_isSome ⟨i.val - 1, by omega⟩ hlt (b ⟨i.val - 1, by omega⟩)
    have hne : i.val ≠ 0 := by omega
    dsimp only [getB]
    rw [dif_neg hne, hw]
  have hgetB_dep : ∀ (b : BType) (i : Fin (d + 1)), dep (getB b i) ≤ i.val := by
    intro b i
    by_cases hi : i.val = 0
    · dsimp only [getB]; rw [dif_pos hi, (hdep_zero_iff χ).mpr rfl]; omega
    · have hsome := hgetB_some b i (by omega)
      have hle := (b ⟨i.val - 1, by omega⟩).2
      rw [hsome] at hle
      dsimp only [depHat] at hle
      omega
  -- Helper: setB b i u replaces coordinate i - 1 by `some u` (when i > 0 and dep u ≤ i)
  let setB : BType → (i : Fin (d + 1)) → (u : Fin k) → dep u ≤ i.val → BType :=
    fun b i u hu j =>
      if h : i.val ≠ 0 ∧ j.val = i.val - 1 then
        ⟨some u, by dsimp [depHat]; omega⟩
      else b j
  -- Key Lemma A: getB (B_fn b) (P i) = x (getB b i)
  have hgetB_B : ∀ (b : BType) (i : Fin (d + 1)), getB (B_fn b) (P i) = x (getB b i) := by
    intro b i
    by_cases hi0 : i.val = 0
    · have hPi0 : (P i).val = 0 := by dsimp [P]; omega
      dsimp only [getB]; rw [dif_pos hPi0, dif_pos hi0, hχ]
    · by_cases hi1 : i.val = 1
      · have hPi0 : (P i).val = 0 := by dsimp [P]; omega
        have hdep1 : dep (getB b i) ≤ 1 := by simpa [hi1] using hgetB_dep b i
        have hx1 : x (getB b i) = χ := by
          have := hiter_ge_dep (getB b i) 1 hdep1
          simpa using this
        dsimp only [getB]; rw [dif_pos hPi0, hx1]
      · have hPi_pos : 0 < (P i).val := by dsimp [P]; omega
        have h1 := hgetB_some (B_fn b) (P i) hPi_pos
        have h2 := hgetB_some b i (by omega)
        have hlt : (P i).val - 1 < d := by dsimp [P]; omega
        have hidx : (⟨(P i).val - 1 + 1, by omega⟩ : Fin (d + 1)) = ⟨i.val - 1, by omega⟩ := by
          ext; dsimp [P]; omega
        have hB : (B_fn b ⟨(P i).val - 1, by omega⟩).1 = Xhat (b ⟨i.val - 1, by omega⟩).1 := by
          dsimp only [B_fn]
          rw [dif_pos hlt]
          exact congr_arg (fun t : Fin (d + 1) => Xhat (b t).1) hidx
        rw [h1, h2] at hB
        exact Option.some.inj hB
  -- Key Lemma B: B_fn (setB b i u hu) = setB (B_fn b) (P i) (x u) _
  have hB_setB : ∀ (b : BType) (i : Fin (d + 1)) (u : Fin k) (hu : dep u ≤ i.val),
      B_fn (setB b i u hu) = setB (B_fn b) (P i) (x u) (by rw [hdep_step]; dsimp [P]; omega) := by
    intro b i u hu
    funext j
    apply Subtype.ext
    by_cases hj : j.val < d
    · dsimp only [B_fn]
      rw [dif_pos hj]
      by_cases hcond : (P i).val ≠ 0 ∧ j.val = (P i).val - 1
      · have hcond' : i.val ≠ 0 ∧ j.val + 1 = i.val - 1 := by dsimp [P] at hcond; omega
        dsimp only [setB]
        rw [dif_pos hcond', dif_pos hcond]
      · have hcond' : ¬ (i.val ≠ 0 ∧ j.val + 1 = i.val - 1) := by dsimp [P] at hcond; omega
        dsimp only [setB]
        rw [dif_neg hcond', dif_neg hcond]
        rw [dif_pos hj]
    · dsimp only [B_fn, setB]
      have hnot : ¬ ((P i).val ≠ 0 ∧ j.val = (P i).val - 1) := by dsimp [P]; omega
      rw [dif_neg hj, dif_neg hnot]
      dsimp only [B_fn]
      rw [dif_neg hj]
  -- Define YType = (Fin (d + 1) × BType) ⊕ {b : BType // getB b ⟨d, Nat.lt_succ_self d⟩ = χ}
  let Vχ := {b : BType // getB b ⟨d, Nat.lt_succ_self d⟩ = χ}
  let YType := (Fin (d + 1) × BType) ⊕ Vχ
  let Y_fn : YType → YType
    | Sum.inl (i, b) => Sum.inl (P i, B_fn b)
    | Sum.inr b' => Sum.inl (⟨d - 1, by omega⟩, B_fn b'.1)
  -- Explicit bijection φ : Fin k × YType ≃ Option (Fin k × Fin (d + 1)) × BType
  let φ_to : Fin k × YType → Option (Fin k × Fin (d + 1)) × BType
    | (u, Sum.inl (i, b)) =>
        if h : dep u ≤ i.val then (some (getB b i, i), setB b i u h)
        else (some (u, i), b)
    | (u, Sum.inr b') =>
        (none, setB b'.1 ⟨d, Nat.lt_succ_self d⟩ u (hdep_le_d u))
  let φ_inv : Option (Fin k × Fin (d + 1)) × BType → Fin k × YType
    | (some (v, i), c) =>
        if h : dep v ≤ i.val then (getB c i, Sum.inl (i, setB c i v h))
        else (v, Sum.inl (i, c))
    | (none, c) =>
        (getB c ⟨d, Nat.lt_succ_self d⟩,
          Sum.inr ⟨setB c ⟨d, Nat.lt_succ_self d⟩ χ (hdep_le_d χ), by
            have hd_pos' : 0 < (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)).val := by dsimp; omega
            have h1 := hgetB_some (setB c ⟨d, Nat.lt_succ_self d⟩ χ (hdep_le_d χ))
              ⟨d, Nat.lt_succ_self d⟩ hd_pos'
            dsimp only [setB] at h1
            rw [dif_pos ⟨by omega, rfl⟩] at h1
            exact (Option.some.inj h1).symm⟩)
  -- Helper lemmas for getB/setB roundtrips
  have hgetB_setB : ∀ (b : BType) (i : Fin (d + 1)) (u : Fin k) (hu : dep u ≤ i.val),
      getB (setB b i u hu) i = u := by
    intro b i u hu
    by_cases hi0 : i.val = 0
    · have hu0 : dep u = 0 := by omega
      have huχ : u = χ := (hdep_zero_iff u).mp hu0
      subst huχ
      dsimp only [getB]; rw [dif_pos hi0]
    · have h1 := hgetB_some (setB b i u hu) i (by omega)
      dsimp only [setB] at h1
      rw [dif_pos ⟨hi0, rfl⟩] at h1
      exact (Option.some.inj h1).symm
  have hsetB_setB : ∀ (b : BType) (i : Fin (d + 1)) (u v : Fin k)
      (hu : dep u ≤ i.val) (hv : dep v ≤ i.val),
      setB (setB b i u hu) i v hv = setB b i v hv := by
    intro b i u v hu hv
    funext j; dsimp only [setB]; split_ifs <;> rfl
  have hsetB_getB : ∀ (b : BType) (i : Fin (d + 1)),
      setB b i (getB b i) (hgetB_dep b i) = b := by
    intro b i
    funext j
    apply Subtype.ext
    dsimp only [setB]
    split_ifs with h
    · have hj : j = ⟨i.val - 1, by omega⟩ := Fin.ext h.2
      have hbj : (b j).1 = (b ⟨i.val - 1, by omega⟩).1 := congr_arg (fun t : Fin (d + 1) => (b t).1) hj
      rw [hbj]
      exact (hgetB_some b i (by omega)).symm
    · rfl
  have hφ_left : Function.LeftInverse φ_inv φ_to := by
    rintro ⟨u, y⟩
    cases y with
    | inl ib =>
      rcases ib with ⟨i, b⟩
      dsimp only [φ_to]
      split_ifs with h
      · dsimp only [φ_inv]
        rw [dif_pos (hgetB_dep b i), hgetB_setB b i u h, hsetB_setB b i u (getB b i) h (hgetB_dep b i), hsetB_getB]
      · dsimp only [φ_inv]
        rw [dif_neg h]
    | inr b' =>
      dsimp only [φ_to, φ_inv]
      refine Prod.ext ?_ (congr_arg Sum.inr (Subtype.ext ?_))
      · exact hgetB_setB b'.1 ⟨d, Nat.lt_succ_self d⟩ u (hdep_le_d u)
      · dsimp only
        rw [hsetB_setB b'.1 ⟨d, Nat.lt_succ_self d⟩ u χ (hdep_le_d u) (hdep_le_d χ)]
        funext j; apply Subtype.ext; dsimp only [setB]
        split_ifs with h
        · have hj : j = ⟨d - 1, by omega⟩ := Fin.ext h.2
          have hbj : (b'.1 j).1 = (b'.1 ⟨d - 1, by omega⟩).1 := congr_arg (fun t : Fin (d + 1) => (b'.1 t).1) hj
          rw [hbj, hgetB_some b'.1 ⟨d, Nat.lt_succ_self d⟩ (by dsimp; omega), b'.2]
        · rfl
  have hφ_right : Function.RightInverse φ_inv φ_to := by
    rintro ⟨a, c⟩
    cases a with
    | some vi =>
      rcases vi with ⟨v, i⟩
      dsimp only [φ_inv]
      split_ifs with h
      · dsimp only [φ_to]
        rw [dif_pos (hgetB_dep c i), hgetB_setB c i v h, hsetB_setB c i v (getB c i) h (hgetB_dep c i), hsetB_getB]
      · dsimp only [φ_to]
        rw [dif_neg h]
    | none =>
      dsimp only [φ_inv, φ_to]
      apply Prod.ext
      · rfl
      · rw [hsetB_setB c ⟨d, Nat.lt_succ_self d⟩ χ (getB c ⟨d, Nat.lt_succ_self d⟩) (hdep_le_d χ) (hgetB_dep c ⟨d, Nat.lt_succ_self d⟩), hsetB_getB]
  let φ : Fin k × YType ≃ Option (Fin k × Fin (d + 1)) × BType :=
    ⟨φ_to, φ_inv, hφ_left, hφ_right⟩
  have hφ_hom : ∀ z, φ (Prod.map x Y_fn z) = Prod.map A_fn B_fn (φ z) := by
    rintro ⟨u, y⟩
    cases y with
    | inl ib =>
      rcases ib with ⟨i, b⟩
      change φ_to (x u, Y_fn (Sum.inl (i, b))) = Prod.map A_fn B_fn (φ_to (u, Sum.inl (i, b)))
      dsimp only [φ_to, Prod.map, Y_fn]
      by_cases h : dep u ≤ i.val
      · have hx_le : dep (x u) ≤ (P i).val := by rw [hdep_step]; dsimp [P]; omega
        rw [dif_pos h, dif_pos hx_le]
        dsimp only [A_fn]
        rw [hgetB_B, hB_setB b i u h]
      · by_cases hstep_le : dep (x u) ≤ (P i).val
        · have hi0 : i.val = 0 := by rw [hdep_step] at hstep_le; dsimp [P] at hstep_le; omega
          have hPi0 : (P i).val = 0 := by dsimp [P]; omega
          have hxu : x u = χ := (hdep_zero_iff (x u)).mp (by omega)
          rw [dif_neg h, dif_pos hstep_le]
          dsimp only [A_fn]
          have hget0 : getB (B_fn b) (P i) = χ := by dsimp only [getB]; rw [dif_pos hPi0]
          have hset0 : setB (B_fn b) (P i) (x u) hstep_le = B_fn b := by
            funext j; dsimp only [setB]; rw [dif_neg (by omega)]
          rw [hget0, hset0, hxu]
        · rw [dif_neg h, dif_neg hstep_le]
    | inr b' =>
      change φ_to (x u, Y_fn (Sum.inr b')) = Prod.map A_fn B_fn (φ_to (u, Sum.inr b'))
      dsimp only [φ_to, Prod.map, Y_fn, A_fn]
      have hx_le : dep (x u) ≤ (⟨d - 1, by omega⟩ : Fin (d + 1)).val := by
        rw [hdep_step]; dsimp; have := hdep_le_d u; omega
      rw [dif_pos hx_le]
      have hPd : P ⟨d, Nat.lt_succ_self d⟩ = ⟨d - 1, by omega⟩ := rfl
      apply Prod.ext
      · exact congr_arg some (Prod.ext (by rw [← hPd, hgetB_B, b'.2, hχ]) rfl)
      · exact (hB_setB b'.1 ⟨d, Nat.lt_succ_self d⟩ u (hdep_le_d u)).symm
  have hdiv_AB : Divides x (Prod.map A_fn B_fn) := divides_of_fintype ⟨φ, hφ_hom⟩
  rcases isPrime_elim hprime hdiv_AB with hdivA | hdivB
  · -- x ∣ A_fn is impossible since |A_fn| = k * (d + 1) + 1 is not divisible by k ≥ 2
    rcases hdivA with ⟨m, y, ⟨e, _⟩⟩
    have hcard := Fintype.card_congr e
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option] at hcard
    have hdvd : k ∣ k * (d + 1) + 1 := ⟨m, hcard.symm⟩
    have h1 : k ∣ 1 := (Nat.dvd_add_right (dvd_mul_right k (d + 1))).mp hdvd
    have := Nat.le_of_dvd Nat.one_pos h1
    omega
  · -- x ∣ B_fn is impossible by counting images of (·^[d-1]) on depth-≤d vertices!
    rcases hdivB with ⟨m, z, ⟨e, he⟩⟩
    -- First compute B_fn^[r] b for all r ≥ 1
    have hXhat_iter : ∀ n u, Xhat^[n] (some u) = some (x^[n] u) := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ n ih => intro u; simp [Function.iterate_succ_apply, Xhat, ih]
    have hB_iter : ∀ r (b : BType) (j : Fin (d + 1)),
        (B_fn^[r] b j).1 =
          if h : j.val + r ≤ d then Xhat^[r] (b ⟨j.val + r, by omega⟩).1
          else Xhat^[d - j.val] none := by
      intro r
      induction r with
      | zero =>
        intro b j
        have hle : j.val + 0 ≤ d := by omega
        rw [dif_pos hle]; simp
      | succ r ih =>
        intro b j
        rw [Function.iterate_succ_apply']
        by_cases hj : j.val < d
        · have hstep : (B_fn (B_fn^[r] b) j).1 = Xhat (B_fn^[r] b ⟨j.val + 1, by omega⟩).1 := by
            dsimp only [B_fn]; rw [dif_pos hj]
          rw [hstep, ih b ⟨j.val + 1, by omega⟩]
          split_ifs with h1 h2 h2
          · rw [← Function.iterate_succ_apply' Xhat]
            have hidx : (⟨(⟨j.val + 1, by omega⟩ : Fin (d + 1)).val + r, by omega⟩ : Fin (d + 1)) = ⟨j.val + (r + 1), by omega⟩ := by ext; dsimp; omega
            rw [hidx]
          · dsimp at h1 h2; omega
          · dsimp at h1 h2; omega
          · rw [← Function.iterate_succ_apply' Xhat]
            congr 1; dsimp; omega
        · have hjd : j.val = d := by omega
          have hstep : (B_fn (B_fn^[r] b) j).1 = none := by
            dsimp only [B_fn]; rw [dif_neg hj]
          rw [hstep, dif_neg (by omega), show d - j.val = 0 by omega, Function.iterate_zero_apply]
    -- Unique fixed point β of B_fn: β j = Xhat^[d - j.val] none
    let β : BType := fun j => ⟨Xhat^[d - j.val] none, by
      have hdep_iter : ∀ n, depHat (Xhat^[n] none) = d + 1 - n := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply', hdepHat_step, ih]; omega
      rw [hdep_iter]; omega⟩
    have hβ_fix : B_fn β = β := by
      funext j; apply Subtype.ext
      by_cases hj : j.val < d
      · dsimp only [B_fn, β]
        rw [dif_pos hj]
        dsimp only
        rw [← Function.iterate_succ_apply' Xhat]
        congr 1; omega
      · dsimp only [B_fn, β]; rw [dif_neg hj, show d - j.val = 0 by omega]; rfl
    have hB_d1 : ∀ b : BType, B_fn^[d + 1] b = β := by
      intro b; funext j; apply Subtype.ext
      rw [hB_iter (d + 1) b j, dif_neg (by omega)]
    have hXhat_d_none_ne : Xhat^[d] none ≠ some χ := by
      have h1 : Xhat^[d] none = some (x^[d - 1] x_max) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega]
        rw [Function.iterate_succ_apply, show Xhat none = some x_max from rfl, hXhat_iter]
      rw [h1]
      intro heq
      have hx_eq : x^[d - 1] x_max = χ := Option.some.inj heq
      have := hdep_le x_max (d - 1) hx_eq
      omega
    -- B_fn^[d] b = β iff (b d).1 = none!
    have hB_d_iff : ∀ b : BType, B_fn^[d] b = β ↔ (b ⟨d, Nat.lt_succ_self d⟩).1 = none := by
      intro b
      constructor
      · intro h
        have h0 := congr_arg (fun c : BType => (c ⟨0, by omega⟩).1) h
        rw [hB_iter d b ⟨0, by omega⟩, dif_pos (by dsimp; omega)] at h0
        dsimp only [β] at h0
        have hval0 : (b ⟨0 + d, by omega⟩).1 = (b ⟨d, Nat.lt_succ_self d⟩).1 := by
          have hEq : (⟨0 + d, by omega⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (Nat.zero_add d)
          exact congr_arg (fun j : Fin (d + 1) => (b j).1) hEq
        rw [hval0] at h0
        simp only [Nat.sub_zero] at h0
        cases hbd : (b ⟨d, Nat.lt_succ_self d⟩).1 with
        | none => rfl
        | some u =>
          rw [hbd, hXhat_iter, hiter_ge_dep u d (hdep_le_d u)] at h0
          exact absurd h0.symm hXhat_d_none_ne
      · intro hnone
        funext j; apply Subtype.ext
        rw [hB_iter d b j]
        by_cases hj0 : j.val = 0
        · rw [dif_pos (by omega)]
          have : (⟨j.val + d, by omega⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ := by ext; dsimp; omega
          rw [this, hnone]; dsimp only [β]; congr 1; omega
        · rw [dif_neg (by omega)]
    -- In particular, d(B) = d + 1: there exists b₀ with B_fn^[d] b₀ ≠ β
    let b_not_d : BType := fun _ => ⟨some χ, by dsimp [depHat]; rw [(hdep_zero_iff χ).mpr rfl]; omega⟩
    have hB_not_d : B_fn^[d] b_not_d ≠ β := by
      intro h
      have := (hB_d_iff b_not_d).mp h
      simp [b_not_d] at this
    -- Count |{B_fn^[d-1] b | B_fn^[d] b = β}| = |{x^[d-1] u | u : Fin k}|
    classical
    let imgX : Finset (Fin k) := Finset.univ.image (fun u : Fin k => x^[d - 1] u)
    let S_B : Finset BType := Finset.univ.filter (fun b : BType => B_fn^[d] b = β)
    let imgB : Finset BType := S_B.image (fun b : BType => B_fn^[d - 1] b)
    have hcard_img : imgB.card = imgX.card := by
      -- Map c ∈ imgB to (c 0).1 (stripped of `some`)
      -- For b ∈ S_B, B_fn^[d-1] b at j = 0 is some (x^[d-1] w) where (b (d-1)).1 = some w;
      -- at j ≥ 1, j + (d - 1) ≥ d: if j = 1, j + (d - 1) = d so it's Xhat^[d-1] (b d) = Xhat^[d-1] none = β 1;
      -- if j ≥ 2, j + (d - 1) > d so it's Xhat^[d - j] none = β j!
      have hB_dm1 : ∀ b ∈ S_B, ∀ j : Fin (d + 1),
          (B_fn^[d - 1] b j).1 =
            if j.val = 0 then Xhat^[d - 1] (b ⟨d - 1, by omega⟩).1
            else (β j).1 := by
        intro b hb j
        have hbd : (b ⟨d, Nat.lt_succ_self d⟩).1 = none :=
          (hB_d_iff b).mp (Finset.mem_filter.mp hb).2
        rw [hB_iter (d - 1) b j]
        by_cases hj0 : j.val = 0
        · rw [dif_pos (by omega), if_pos hj0]
          have hidx : (⟨j.val + (d - 1), by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ := by ext; dsimp; omega
          rw [hidx]
        · rw [if_neg hj0]
          by_cases hj1 : j.val = 1
          · rw [dif_pos (by omega)]
            have : (⟨j.val + (d - 1), by omega⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ := by
              ext; dsimp; omega
            rw [this, hbd]; dsimp only [β]; congr 1; omega
          · rw [dif_neg (by omega)]
      refine Finset.card_bij (fun c _ => match (c ⟨0, by omega⟩).1 with | some u => u | none => χ) ?_ ?_ ?_
      · intro c hc
        rcases Finset.mem_image.mp hc with ⟨b, hb, rfl⟩
        rw [hB_dm1 b hb ⟨0, by omega⟩, if_pos rfl]
        obtain ⟨w, hw⟩ := hV_isSome ⟨d - 1, by omega⟩ (by dsimp; omega) (b ⟨d - 1, by omega⟩)
        rw [hw, hXhat_iter]
        exact Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩
      · intro c₁ hc₁ c₂ hc₂ heq
        rcases Finset.mem_image.mp hc₁ with ⟨b₁, hb₁, rfl⟩
        rcases Finset.mem_image.mp hc₂ with ⟨b₂, hb₂, rfl⟩
        funext j; apply Subtype.ext
        rw [hB_dm1 b₁ hb₁ j, hB_dm1 b₂ hb₂ j]
        by_cases hj0 : j.val = 0
        · rw [if_pos hj0, if_pos hj0]
          have h01 := hB_dm1 b₁ hb₁ ⟨0, by omega⟩
          have h02 := hB_dm1 b₂ hb₂ ⟨0, by omega⟩
          rw [if_pos rfl] at h01 h02
          obtain ⟨w₁, hw₁⟩ := hV_isSome ⟨d - 1, by omega⟩ (by dsimp; omega) (b₁ ⟨d - 1, by omega⟩)
          obtain ⟨w₂, hw₂⟩ := hV_isSome ⟨d - 1, by omega⟩ (by dsimp; omega) (b₂ ⟨d - 1, by omega⟩)
          rw [hw₁, hXhat_iter] at h01 ⊢
          rw [hw₂, hXhat_iter] at h02 ⊢
          rw [h01, h02] at heq
          exact congr_arg some heq
        · rw [if_neg hj0, if_neg hj0]
      · intro u hu
        rcases Finset.mem_image.mp hu with ⟨w, _, rfl⟩
        -- Build b ∈ S_B with (b (d - 1)).1 = some w and (b d).1 = none
        let bw : BType := fun j =>
          if h1 : j.val = d then ⟨none, by dsimp [depHat]; omega⟩
          else if h2 : j.val = d - 1 then ⟨some w, by dsimp [depHat]; have := hdep_le_d w; omega⟩
          else ⟨some χ, by dsimp [depHat]; rw [(hdep_zero_iff χ).mpr rfl]; omega⟩
        have hbw_mem : bw ∈ S_B := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, (hB_d_iff bw).mpr ?_⟩
          simp [bw]
        refine ⟨B_fn^[d - 1] bw, Finset.mem_image.mpr ⟨bw, hbw_mem, rfl⟩, ?_⟩
        rw [hB_dm1 bw hbw_mem ⟨0, by omega⟩, if_pos rfl]
        have hbd1 : (bw ⟨d - 1, by omega⟩).1 = some w := by
          dsimp only [bw]
          rw [dif_neg (by omega), dif_pos rfl]
        rw [hbd1, hXhat_iter]
    -- Now use e : Fin k × Fin m ≃ BType to get fixed point ζ of z and n_X * n_Z = n_B = n_X!
    have hprod_iter : ∀ n (p : Fin k × Fin m), (Prod.map x z)^[n] p = (x^[n] p.1, z^[n] p.2) := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ n ih => intro p; simp [Function.iterate_succ_apply', ih]
    let pβ := e.symm β
    have hpβ_fix : Prod.map x z pβ = pβ := by
      apply e.injective
      rw [he, show e pβ = β from e.apply_symm_apply β, hβ_fix]
    have hζ_fix : z pβ.2 = pβ.2 := (Prod.mk.injEq _ _ _ _).mp hpβ_fix |>.2
    let ζ := pβ.2
    have hpβ_1 : pβ.1 = χ := by
      have hfix1 : x pβ.1 = pβ.1 := (Prod.mk.injEq _ _ _ _).mp hpβ_fix |>.1
      have h1 : x^[dep pβ.1] pβ.1 = pβ.1 := by
        generalize dep pβ.1 = r
        induction r with
        | zero => rfl
        | succ r ih => rw [Function.iterate_succ_apply', ih, hfix1]
      rw [hdep_spec pβ.1] at h1
      exact h1.symm
    have hS_prod : ∀ p : Fin k × Fin m,
        B_fn^[d] (e p) = β ↔ z^[d] p.2 = ζ := by
      intro p
      rw [← iso_iterate e he d p, show β = e pβ from (e.apply_symm_apply β).symm,
        e.injective.eq_iff, hprod_iter, Prod.mk.injEq, hpβ_1, hiter_ge_dep p.1 d (hdep_le_d p.1)]
      simp [ζ, pβ]
    let S_Z : Finset (Fin m) := Finset.univ.filter (fun v : Fin m => z^[d] v = ζ)
    let imgZ : Finset (Fin m) := S_Z.image (fun v : Fin m => z^[d - 1] v)
    have hcard_imgB_eq : imgB.card = imgX.card * imgZ.card := by
      have h1 : imgB.card = (imgX ×ˢ imgZ).card := by
        refine Finset.card_bij (fun c _ => e.symm c) ?_ ?_ ?_
        · intro c hc
          rcases Finset.mem_image.mp hc with ⟨b, hb, rfl⟩
          have hb' : B_fn^[d] b = β := (Finset.mem_filter.mp hb).2
          let p := e.symm b
          have hp_S : z^[d] p.2 = ζ := (hS_prod p).mp (by simpa [p] using hb')
          have heq : e.symm (B_fn^[d - 1] b) = (x^[d - 1] p.1, z^[d - 1] p.2) := by
            apply e.injective
            rw [e.apply_symm_apply, ← hprod_iter, iso_iterate e he (d - 1) p,
              show e p = b from e.apply_symm_apply b]
          rw [heq, Finset.mem_product]
          exact ⟨Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, rfl⟩,
            Finset.mem_image.mpr ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_S⟩, rfl⟩⟩
        · intro c₁ _ c₂ _ h; exact e.symm.injective h
        · intro q hq
          rw [Finset.mem_product] at hq
          rcases Finset.mem_image.mp hq.1 with ⟨u, _, hu⟩
          rcases Finset.mem_image.mp hq.2 with ⟨v, hv, hv_eq⟩
          have hv_S : z^[d] v = ζ := (Finset.mem_filter.mp hv).2
          have hb_S : e (u, v) ∈ S_B :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS_prod (u, v)).mpr hv_S⟩
          refine ⟨B_fn^[d - 1] (e (u, v)), Finset.mem_image.mpr ⟨e (u, v), hb_S, rfl⟩, ?_⟩
          apply e.injective
          rw [e.apply_symm_apply, ← iso_iterate e he (d - 1) (u, v), hprod_iter, hu, hv_eq]
      rw [h1, Finset.card_product]
    have himgX_pos : 0 < imgX.card :=
      Finset.Nonempty.card_pos ⟨x^[d - 1] χ, Finset.mem_image.mpr ⟨χ, Finset.mem_univ _, rfl⟩⟩
    have himgZ_eq1 : imgZ.card = 1 := by
      rw [hcard_img] at hcard_imgB_eq
      exact Nat.eq_of_mul_eq_mul_left himgX_pos (by linarith)
    have hζ_iter : ∀ n, z^[n] ζ = ζ := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, hζ_fix]
    have hζ_mem : ζ ∈ imgZ := by
      refine Finset.mem_image.mpr ⟨ζ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hζ_iter d⟩, hζ_iter (d - 1)⟩
    have hall_Z_dm1 : ∀ v : Fin m, z^[d] v = ζ → z^[d - 1] v = ζ := by
      intro v hv
      have hv_mem : z^[d - 1] v ∈ imgZ :=
        Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
      rcases Finset.card_eq_one.mp himgZ_eq1 with ⟨a, ha⟩
      rw [ha, Finset.mem_singleton] at hζ_mem hv_mem
      rw [hv_mem, hζ_mem]
    -- But every v : Fin m satisfies z^[d + 1] v = ζ (since B_fn^[d + 1] = β)!
    have hall_Z_d1 : ∀ v : Fin m, z^[d + 1] v = ζ := by
      intro v
      have h1 : B_fn^[d + 1] (e (χ, v)) = β := hB_d1 (e (χ, v))
      rw [← iso_iterate e he (d + 1) (χ, v), show β = e pβ from (e.apply_symm_apply β).symm,
        e.injective.eq_iff, hprod_iter, Prod.mk.injEq] at h1
      exact h1.2
    -- Apply hall_Z_dm1 to z v: z^[d] (z v) = z^[d + 1] v = ζ implies z^[d] v = z^[d - 1] (z v) = ζ!
    have hall_Z_d : ∀ v : Fin m, z^[d] v = ζ := by
      intro v
      have h1 : z^[d] (z v) = ζ := by rw [← Function.iterate_succ_apply, hall_Z_d1 v]
      have h2 := hall_Z_dm1 (z v) h1
      rwa [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hd_pos] at h2
    -- Therefore B_fn^[d] b_not_d = β, contradiction!
    have hcontra : B_fn^[d] b_not_d = β := by
      have := (hS_prod (e.symm b_not_d)).mpr (hall_Z_d (e.symm b_not_d).2)
      simpa using this
    exact hB_not_d hcontra

end OMA.P_arxiv_2509_19940

open OMA.P_arxiv_2509_19940 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_19940.main := by
  intro k x hk hprime
  have hconn := prime_connected hk x hprime
  obtain ⟨χ, hχ⟩ := prime_has_fixed_point hk x hprime hconn
  exact not_prime_fixed_point hk x hconn hχ hprime
