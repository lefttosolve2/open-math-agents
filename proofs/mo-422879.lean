import OMAStatements.S_mo_422879

namespace OMA.P_mo_422879

private lemma part1a (R S : Type) [Ring R] [Ring S] (φ : R →+* S)
    (θX : R → R) (θY : S → S)
    (hnat : ∀ x, φ (θX x) = θY (φ x))
    (h0 : θY 0 = 0) :
    ∀ x, φ x = 0 → φ (θX x) = 0 := by
  intro x hx
  rw [hnat x, hx, h0]

private lemma part1b (R : Type) [CommRing R] (hchar2 : ∀ r : R, r + r = 0)
    (Sq1 : R → R) (x y : R)
    (hadd : ∀ a b, Sq1 (a + b) = Sq1 a + Sq1 b)
    (hmul : ∀ a b, Sq1 (a * b) = Sq1 a * b + a * Sq1 b)
    (hx : Sq1 x = x ^ 2) (hy : Sq1 y = y ^ 2) :
    Sq1 (x ^ 3 + y ^ 3) = x ^ 4 + y ^ 4 := by
  have hcube : ∀ z : R, Sq1 z = z ^ 2 → Sq1 (z ^ 3) = z ^ 4 := by
    intro z hz
    have hsq : Sq1 (z * z) = 0 := by
      rw [hmul, hz, show z ^ 2 * z = z * z ^ 2 from mul_comm _ _, hchar2]
    have h2 : z ^ 2 = z * z := by rw [pow_succ, pow_one]
    have h3 : z ^ 3 = (z * z) * z := by rw [pow_succ, h2]
    have h4 : z ^ 4 = (z * z) * z ^ 2 := by rw [pow_succ, pow_succ, h2, mul_assoc]
    rw [h3, hmul, hsq, zero_mul, zero_add, hz, ← h4]
  rw [hadd, hcube x hx, hcube y hy]

private lemma part1c :
    let mulF4 : (ZMod 2 × ZMod 2) → (ZMod 2 × ZMod 2) → (ZMod 2 × ZMod 2) :=
      fun p q => (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1 + p.2 * q.2)
    let α : ZMod 2 × ZMod 2 := (0, 1)
    let oneF4 : ZMod 2 × ZMod 2 := (1, 0)
    let α2 := mulF4 α α
    let α3 := mulF4 α2 α
    let α4 := mulF4 α3 α
    (α3.1 + oneF4.1, α3.2 + oneF4.2) = (0, 0) ∧
    (α4.1 + oneF4.1, α4.2 + oneF4.2) ≠ (0, 0) := by
  decide

private lemma cancel_mid {D : Type} [AddCommGroup D] (a b c : D) :
    a - c = a - b + (-c + b) := by
  rw [add_comm (-c) b, ← add_assoc, sub_add_cancel, sub_eq_add_neg]

private lemma part2 (C D : Type) [Ring C] [Ring D]
    (dC : C →+ C) (εC : C →+* C)
    (dD : D →+ D) (εD : D →+* D)
    (φ : C →+* D)
    (_hdC2 : ∀ x, dC (dC x) = 0)
    (hεC2 : ∀ x, εC (εC x) = x)
    (hdCε : ∀ x, dC (εC x) = -εC (dC x))
    (hLeibC : ∀ x y, dC (x * y) = dC x * y + εC x * dC y)
    (_hdD2 : ∀ x, dD (dD x) = 0)
    (hεD2 : ∀ x, εD (εD x) = x)
    (hdDε : ∀ x, dD (εD x) = -εD (dD x))
    (hLeibD : ∀ x y, dD (x * y) = dD x * y + εD x * dD y)
    (hφd : ∀ x, φ (dC x) = dD (φ x))
    (hφε : ∀ x, φ (εC x) = εD (φ x))
    (a b c s t : C)
    (ha : dC a = 0) (hb : dC b = 0) (hc : dC c = 0)
    (hs : dC s = a * b) (ht : dC t = b * c) :
    dC (s * c - εC a * t) = 0 ∧
    ((∃ u : D, φ a = dD u) → (∃ v : D, φ c = dD v) →
      ∃ w : D, φ (s * c - εC a * t) = dD w) := by
  constructor
  · rw [map_sub, hLeibC, hLeibC, hs, hc, mul_zero, add_zero, hdCε, ha, map_zero, neg_zero,
      zero_mul, zero_add, hεC2, ht, mul_assoc, sub_self]
  · rintro ⟨u, hu⟩ ⟨v, hv⟩
    let z : D := φ s - u * φ b
    have hdz : dD z = 0 := by
      dsimp [z]
      rw [map_sub, ← hφd s, hs, map_mul, hLeibD, ← hu, ← hφd b, hb, map_zero, mul_zero,
        add_zero, sub_self]
    refine ⟨εD z * v + εD u * φ t, ?_⟩
    rw [map_add, hLeibD, hLeibD, hdDε, hdz, map_zero, neg_zero, zero_mul, zero_add,
      hεD2, ← hv, hdDε, ← hu, hεD2, ← hφd t, ht, map_mul, map_sub, map_mul, map_mul, hφε]
    dsimp [z]
    rw [sub_mul, neg_mul, mul_assoc]
    exact cancel_mid (φ s * φ c) (u * (φ b * φ c)) (εD (φ a) * φ t)

private lemma zmod2_assoc_lin (a b c d e f : ZMod 2) :
    a * b * c + (a * d + e * b) * f = a * (b * c + d * f) + e * (b * f) := by
  decide +revert

private lemma zmod2_assoc_deg2 (x0 y0 z0 x1 y1 y2 z2 xi yi zi : ZMod 2) :
    x0 * y0 * zi + (x0 * yi + xi * y0 + x1 * y2) * z0 + (x0 * y1 + x1 * y0) * z2 =
      x0 * (y0 * zi + yi * z0 + y1 * z2) + xi * (y0 * z0) + x1 * (y0 * z2 + y2 * z0) := by
  decide +revert

private lemma part3 :
    let mulB : (Fin 9 → ZMod 2) → (Fin 9 → ZMod 2) → (Fin 9 → ZMod 2) :=
      fun x y i =>
        match i.1 with
        | 0 => x 0 * y 0
        | 6 => x 0 * y 6 + x 6 * y 0 + x 1 * y 2
        | 7 => x 0 * y 7 + x 7 * y 0 + x 2 * y 3
        | 8 => x 0 * y 8 + x 8 * y 0 + x 4 * y 3
        | _ => x 0 * y i + x i * y 0
    let dB : (Fin 9 → ZMod 2) → (Fin 9 → ZMod 2) :=
      fun x i =>
        match i.1 with
        | 6 => x 4
        | 7 => x 5
        | _ => 0
    let oneB : Fin 9 → ZMod 2 := fun i => if i = 0 then 1 else 0
    let aB : Fin 9 → ZMod 2 := fun i => if i = 1 then 1 else 0
    let bB : Fin 9 → ZMod 2 := fun i => if i = 2 then 1 else 0
    let cB : Fin 9 → ZMod 2 := fun i => if i = 3 then 1 else 0
    let sB : Fin 9 → ZMod 2 := fun i => if i = 4 then 1 else 0
    let tB : Fin 9 → ZMod 2 := fun i => if i = 5 then 1 else 0
    let mB : Fin 9 → ZMod 2 := fun i => if i = 8 then 1 else 0
    let I : (Fin 9 → ZMod 2) → Prop :=
      fun x => dB x = 0 ∧ x 0 = 0 ∧ x 2 = 0 ∧ x 8 = 0
    (∀ x y z, mulB (mulB x y) z = mulB x (mulB y z)) ∧
    (∀ x, mulB oneB x = x ∧ mulB x oneB = x) ∧
    (∀ x, dB (dB x) = 0) ∧
    (∀ x y, dB (mulB x y) = mulB (dB x) y + mulB x (dB y)) ∧
    (∀ x y, I x → dB y = 0 → I (mulB x y) ∧ I (mulB y x)) ∧
    (∀ x, dB x = 0 → x 0 = 0 → ∃ w, dB w = mulB x x) ∧
    dB aB = 0 ∧ dB bB = 0 ∧ dB cB = 0 ∧
    dB sB = mulB aB bB ∧ dB tB = mulB bB cB ∧
    mulB sB cB - mulB aB tB = mB ∧
    I aB ∧ I cB ∧ dB mB = 0 ∧ ¬ I mB ∧
    (∀ (D : Type) [Ring D] (dD : D →+ D) (εD : D →+* D)
      (φ : (Fin 9 → ZMod 2) → D),
      (∀ x, dD (dD x) = 0) →
      (∀ x, εD (εD x) = x) →
      (∀ x, dD (εD x) = -εD (dD x)) →
      (∀ x y, dD (x * y) = dD x * y + εD x * dD y) →
      (∀ x y, φ (x + y) = φ x + φ y) →
      (∀ x y, φ (mulB x y) = φ x * φ y) →
      (∀ x, φ (dB x) = dD (φ x)) →
      (∀ x, φ x = εD (φ x)) →
      ¬ (∀ x, dB x = 0 → ((∃ u : D, φ x = dD u) ↔ I x))) := by
  intro mulB dB oneB aB bB cB sB tB mB I
  have hassoc : ∀ x y z, mulB (mulB x y) z = mulB x (mulB y z) := by
    intro x y z
    funext i
    match i with
    | ⟨0, _⟩ => dsimp [mulB]; exact mul_assoc _ _ _
    | ⟨1, _⟩ => dsimp [mulB]; exact zmod2_assoc_lin _ _ _ _ _ _
    | ⟨2, _⟩ => dsimp [mulB]; exact zmod2_assoc_lin _ _ _ _ _ _
    | ⟨3, _⟩ => dsimp [mulB]; exact zmod2_assoc_lin _ _ _ _ _ _
    | ⟨4, _⟩ => dsimp [mulB]; exact zmod2_assoc_lin _ _ _ _ _ _
    | ⟨5, _⟩ => dsimp [mulB]; exact zmod2_assoc_lin _ _ _ _ _ _
    | ⟨6, _⟩ => dsimp [mulB]; exact zmod2_assoc_deg2 _ _ _ _ _ _ _ _ _ _
    | ⟨7, _⟩ => dsimp [mulB]; exact zmod2_assoc_deg2 _ _ _ _ _ _ _ _ _ _
    | ⟨8, _⟩ => dsimp [mulB]; exact zmod2_assoc_deg2 _ _ _ _ _ _ _ _ _ _
  have hone : ∀ x, mulB oneB x = x ∧ mulB x oneB = x := by
    intro x
    constructor
    · funext i
      match i with
      | ⟨0, _⟩ => dsimp [mulB, oneB]; simp
      | ⟨1, _⟩ => dsimp [mulB, oneB]; simp
      | ⟨2, _⟩ => dsimp [mulB, oneB]; simp
      | ⟨3, _⟩ => dsimp [mulB, oneB]; simp
      | ⟨4, _⟩ => dsimp [mulB, oneB]; simp
      | ⟨5, _⟩ => dsimp [mulB, oneB]; simp
      | ⟨6, _⟩ => dsimp [mulB, oneB]; simp
      | ⟨7, _⟩ => dsimp [mulB, oneB]; simp
      | ⟨8, _⟩ => dsimp [mulB, oneB]; simp
    · funext i
      match i with
      | ⟨0, _⟩ => dsimp [mulB, oneB]; simp
      | ⟨1, _⟩ => dsimp [mulB, oneB]; simp
      | ⟨2, _⟩ => dsimp [mulB, oneB]; simp
      | ⟨3, _⟩ => dsimp [mulB, oneB]; simp
      | ⟨4, _⟩ => dsimp [mulB, oneB]; simp
      | ⟨5, _⟩ => dsimp [mulB, oneB]; simp
      | ⟨6, _⟩ => dsimp [mulB, oneB]; simp
      | ⟨7, _⟩ => dsimp [mulB, oneB]; simp
      | ⟨8, _⟩ => dsimp [mulB, oneB]; simp
  have hd2 : ∀ x, dB (dB x) = 0 := by
    intro x
    funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => rfl
  have hLeib : ∀ x y, dB (mulB x y) = mulB (dB x) y + mulB x (dB y) := by
    intro x y
    funext i
    match i with
    | ⟨0, _⟩ => dsimp [mulB, dB]; simp
    | ⟨1, _⟩ => dsimp [mulB, dB]; simp
    | ⟨2, _⟩ => dsimp [mulB, dB]; simp
    | ⟨3, _⟩ => dsimp [mulB, dB]; simp
    | ⟨4, _⟩ => dsimp [mulB, dB]; simp
    | ⟨5, _⟩ => dsimp [mulB, dB]; simp
    | ⟨6, _⟩ => dsimp [mulB, dB]; simp [add_comm]
    | ⟨7, _⟩ => dsimp [mulB, dB]; simp [add_comm]
    | ⟨8, _⟩ => dsimp [mulB, dB]; simp
  have hdb_iff : ∀ x, dB x = 0 → x 4 = 0 ∧ x 5 = 0 := by
    intro x hx
    exact ⟨congrFun hx 6, congrFun hx 7⟩
  have hmul_zero_d : ∀ x y, dB x = 0 → dB y = 0 → dB (mulB x y) = 0 := by
    intro x y hdx hdy
    rw [hLeib, hdx, hdy]
    funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ =>
      dsimp [mulB]; simp
  have hideal : ∀ x y, I x → dB y = 0 → I (mulB x y) ∧ I (mulB y x) := by
    intro x y ⟨hdx, hx0, hx2, hx8⟩ hdy
    have hx45 := hdb_iff x hdx
    have hy45 := hdb_iff y hdy
    refine ⟨⟨hmul_zero_d x y hdx hdy, ?_, ?_, ?_⟩, ⟨hmul_zero_d y x hdy hdx, ?_, ?_, ?_⟩⟩
    · simp [mulB, hx0]
    · simp [mulB, hx0, hx2]
    · simp [mulB, hx0, hx8, hx45.1]
    · simp [mulB, hx0]
    · simp [mulB, hx0, hx2]
    · simp [mulB, hx0, hx8, hy45.1]
  have hsq : ∀ x, dB x = 0 → x 0 = 0 → ∃ w, dB w = mulB x x := by
    intro x hdx hx0
    have hx45 := hdb_iff x hdx
    refine ⟨fun i => if i = 4 then x 1 * x 2 else if i = 5 then x 2 * x 3 else 0, ?_⟩
    funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ =>
      simp [dB, mulB, hx0, hx45.1]
  have hda : dB aB = 0 := by funext i; match i with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩|⟨8,_⟩ => rfl
  have hdb : dB bB = 0 := by funext i; match i with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩|⟨8,_⟩ => rfl
  have hdc : dB cB = 0 := by funext i; match i with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩|⟨8,_⟩ => rfl
  have hds : dB sB = mulB aB bB := by
    funext i; match i with
    | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩|⟨8,_⟩ => simp [dB, mulB, sB, aB, bB]
  have hdt : dB tB = mulB bB cB := by
    funext i; match i with
    | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩|⟨8,_⟩ => simp [dB, mulB, tB, bB, cB]
  have hm_eq : mulB sB cB - mulB aB tB = mB := by
    funext i; match i with
    | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩|⟨8,_⟩ => simp [mulB, sB, cB, aB, tB, mB]
  have hIa : I aB := ⟨hda, rfl, rfl, rfl⟩
  have hIc : I cB := ⟨hdc, rfl, rfl, rfl⟩
  have hdm : dB mB = 0 := by funext i; match i with | ⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩|⟨8,_⟩ => rfl
  have hnIm : ¬ I mB := by
    rintro ⟨_, _, _, hm8⟩
    exact absurd hm8 (by decide)
  have hno_realize :
      ∀ (D : Type) [Ring D] (dD : D →+ D) (εD : D →+* D)
        (φ : (Fin 9 → ZMod 2) → D),
        (∀ x, dD (dD x) = 0) →
        (∀ x, εD (εD x) = x) →
        (∀ x, dD (εD x) = -εD (dD x)) →
        (∀ x y, dD (x * y) = dD x * y + εD x * dD y) →
        (∀ x y, φ (x + y) = φ x + φ y) →
        (∀ x y, φ (mulB x y) = φ x * φ y) →
        (∀ x, φ (dB x) = dD (φ x)) →
        (∀ x, φ x = εD (φ x)) →
        ¬ (∀ x, dB x = 0 → ((∃ u : D, φ x = dD u) ↔ I x)) := by
    intro D _ dD εD φ _hdD2 hεD2 hdDε hLeibD hφadd hφmul hφd hφε hker
    have hφ0 : φ 0 = 0 := by
      have h := hφadd 0 0
      rw [add_zero] at h
      exact add_left_cancel (h.symm.trans (add_zero (φ 0)).symm)
    have hφsub : ∀ x y, φ (x - y) = φ x - φ y := by
      intro x y
      have h := hφadd (x - y) y
      rw [sub_add_cancel] at h
      exact eq_sub_of_add_eq h.symm
    rcases (hker aB hda).mpr hIa with ⟨u, hu⟩
    rcases (hker cB hdc).mpr hIc with ⟨v, hv⟩
    let z : D := φ sB - u * φ bB
    have hdz : dD z = 0 := by
      dsimp [z]
      rw [map_sub, ← hφd sB, hds, hφmul, hLeibD, ← hu, ← hφd bB, hdb, hφ0, mul_zero,
        add_zero, sub_self]
    have hmw : φ mB = dD (εD z * v + εD u * φ tB) := by
      rw [← hm_eq, hφsub, hφmul, hφmul, map_add, hLeibD, hLeibD, hdDε, hdz, map_zero,
        neg_zero, zero_mul, zero_add, hεD2, ← hv, hdDε, ← hu, ← hφε aB, hεD2, ← hφd tB,
        hdt, hφmul]
      dsimp [z]
      rw [sub_mul, neg_mul, mul_assoc]
      exact cancel_mid (φ sB * φ cB) (u * (φ bB * φ cB)) (φ aB * φ tB)
    have hIm : I mB := (hker mB hdm).mp ⟨εD z * v + εD u * φ tB, hmw⟩
    exact hnIm hIm
  exact ⟨hassoc, hone, hd2, hLeib, hideal, hsq, hda, hdb, hdc, hds, hdt, hm_eq, hIa, hIc, hdm,
    hnIm, hno_realize⟩

end OMA.P_mo_422879

theorem OMA.solution : type_of% @OMA.S_mo_422879.main :=
  ⟨OMA.P_mo_422879.part1a, OMA.P_mo_422879.part1b, OMA.P_mo_422879.part1c,
    OMA.P_mo_422879.part2, OMA.P_mo_422879.part3⟩
