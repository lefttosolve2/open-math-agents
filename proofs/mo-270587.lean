import OMAStatements.S_mo_270587
import Mathlib


theorem OMA.p1 : ((∀ (n : ℤ), n ≠ 0 → ∀ x : ℚ, ∃ y : ℚ, (n : ℚ) * y = x) ∧
     (let tMul : (ℕ → ℚ) → (ℕ → ℚ) := fun q k =>
        match k with
        | 0 => 0
        | k + 1 => q k
      let onePoly : ℕ → ℚ := fun k => if k = 0 then 1 else 0
      (∀ q₁ q₂, tMul q₁ = tMul q₂ → q₁ = q₂) ∧
      (¬ ∃ q : ℕ → ℚ, tMul q = onePoly))) := by
  refine ⟨?_, ?_⟩
  · intro n hn x
    have : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
    exact ⟨x / n, by field_simp⟩
  · intro tMul onePoly
    refine ⟨?_, ?_⟩
    · intro q1 q2 h
      funext k
      have := congrFun h (k + 1)
      simpa [tMul] using this
    · rintro ⟨q, hq⟩
      have := congrFun hq 0
      simp [tMul, onePoly] at this

theorem OMA.p2 : (∀ (TK TL TM TZ TH : Type)
      [AddCommGroup TK] [AddCommGroup TL] [AddCommGroup TM]
      [AddCommGroup TZ] [AddCommGroup TH]
      (Tf : TK →+ TL) (Tg : TL →+ TM)
      (Tι : TZ →+ TL) (Tf' : TK →+ TZ) (Tπ : TZ →+ TH),
      (∀ x, Tι (Tf' x) = Tf x) →
      (∀ z, Tg (Tι z) = 0) →
      (∀ z₁ z₂, Tι z₁ = Tι z₂ → z₁ = z₂) →
      (∀ y, Tg y = 0 → ∃ z, Tι z = y) →
      (∀ h, ∃ z, Tπ z = h) →
      (∀ x, Tπ (Tf' x) = 0) →
      (∀ z, Tπ z = 0 → ∃ x, Tf' x = z) →
      (∀ h : TH, ∃ y : TL, Tg y = 0 ∧ ∃ z : TZ, Tι z = y ∧ Tπ z = h) ∧
      (∀ (y₁ y₂ : TL) (z₁ z₂ : TZ), Tι z₁ = y₁ → Tι z₂ = y₂ →
        (Tπ z₁ = Tπ z₂ ↔ ∃ x : TK, y₁ - y₂ = Tf x))) := by
  intro TK TL TM TZ TH _ _ _ _ _ Tf Tg Tι Tf' Tπ h1 h2 h3 h4 h5 h6 h7
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨z, rfl⟩ := h5 h
    exact ⟨Tι z, h2 z, z, rfl, rfl⟩
  · rintro y1 y2 z1 z2 rfl rfl
    constructor
    · intro h
      have : Tπ (z1 - z2) = 0 := by rw [map_sub, h, sub_self]
      obtain ⟨x, hx⟩ := h7 _ this
      exact ⟨x, by rw [← h1, hx, map_sub]⟩
    · rintro ⟨x, hx⟩
      have : Tι (z1 - z2) = Tι (Tf' x) := by rw [map_sub, hx, h1]
      have := h3 _ _ this
      have h' : Tπ (z1 - z2) = 0 := by rw [this, h6]
      rw [map_sub, sub_eq_zero] at h'
      exact h'


theorem OMA.p3 : (∀ (H0Z H0J : ℕ → Type) (H : ℕ → ℕ → Type)
      [∀ k, AddCommGroup (H0Z k)] [∀ k, AddCommGroup (H0J k)]
      [∀ q k, AddCommGroup (H q k)]
      (ι0 : ∀ k, H0Z k →+ H0J k)
      (π0 : ∀ k, H0J k →+ H0Z (k + 1))
      (δ0 : ∀ k, H0Z (k + 1) →+ H 1 k)
      (δ : ∀ q k, 1 ≤ q → H q (k + 1) →+ H (q + 1) k),
      (∀ k x, ι0 k x = 0 → x = 0) →
      (∀ k x, π0 k (ι0 k x) = 0) →
      (∀ k y, π0 k y = 0 → ∃ x, ι0 k x = y) →
      (∀ k y, δ0 k (π0 k y) = 0) →
      (∀ k z, δ0 k z = 0 → ∃ y, π0 k y = z) →
      (∀ k h, ∃ z, δ0 k z = h) →
      (∀ q k (hq : 1 ≤ q) x, δ q k hq x = 0 → x = 0) →
      (∀ q k (hq : 1 ≤ q) y, ∃ x, δ q k hq x = y) →
      let d : ∀ k, H0J k →+ H0J (k + 1) := fun k => (ι0 (k + 1)).comp (π0 k)
      (∀ k y, d (k + 1) (d k y) = 0) ∧
      ((∀ x, d 0 (ι0 0 x) = 0) ∧
       (∀ x₁ x₂, ι0 0 x₁ = ι0 0 x₂ → x₁ = x₂) ∧
       (∀ y, d 0 y = 0 → ∃ x, ι0 0 x = y)) ∧
      (∀ m k, ∃ (f : H 1 (k + m) →+ H (m + 1) k),
        (∀ x, f x = 0 → x = 0) ∧ (∀ y, ∃ x, f x = y)) ∧
      (∀ m,
        (∀ y : H0J (m + 1), d (m + 1) y = 0 ↔ ∃ z : H0Z (m + 1), ι0 (m + 1) z = y) ∧
        ∃ (ψ : H0Z (m + 1) →+ H (m + 1) 0),
          (∀ h : H (m + 1) 0, ∃ z : H0Z (m + 1), ψ z = h) ∧
          (∀ z : H0Z (m + 1), ψ z = 0 ↔ ∃ x : H0J m, d m x = ι0 (m + 1) z))) := by
  intro H0Z H0J H _ _ _ ι0 π0 δ0 δ hinj hcomp hexJ hdp hexZ hδ0s hδinj hδsurj d
  have hd : ∀ k y, d k y = ι0 (k + 1) (π0 k y) := fun k y => rfl
  have iinj : ∀ k x1 x2, ι0 k x1 = ι0 k x2 → x1 = x2 := by
    intro k x1 x2 h
    have : ι0 k (x1 - x2) = 0 := by rw [map_sub, h, sub_self]
    exact sub_eq_zero.mp (hinj k _ this)
  have key : ∀ m k j, j = k + m → ∃ (f : H 1 j →+ H (m + 1) k),
      (∀ x, f x = 0 → x = 0) ∧ (∀ y, ∃ x, f x = y) := by
    intro m; induction m with
    | zero => intro k j hj; subst hj; exact ⟨AddMonoidHom.id _, fun x h => h, fun y => ⟨y, rfl⟩⟩
    | succ m ih =>
      intro k j hj
      obtain ⟨g, gi, gs⟩ := ih (k+1) j (by omega)
      refine ⟨(δ (m+1) k (by omega)).comp g, fun x h => gi x (hδinj _ _ _ _ h), fun y => ?_⟩
      obtain ⟨w, rfl⟩ := hδsurj (m+1) k (by omega) y
      obtain ⟨x, rfl⟩ := gs w
      exact ⟨x, rfl⟩
  have kerd : ∀ k (y : H0J (k + 1)), d (k + 1) y = 0 ↔ ∃ z : H0Z (k + 1), ι0 (k + 1) z = y := by
    intro k y
    constructor
    · intro h
      rw [hd] at h
      exact hexJ _ _ (hinj _ _ h)
    · rintro ⟨z, rfl⟩
      rw [hd, hcomp, map_zero]
  refine ⟨?_, ⟨?_, iinj 0, ?_⟩, fun m k => key m k (k + m) rfl, ?_⟩
  · intro k y
    rw [hd (k + 1), hd k, hcomp, map_zero]
  · intro x
    rw [hd, hcomp, map_zero]
  · intro y h
    rw [hd] at h
    exact hexJ _ _ (hinj _ _ h)
  · intro m
    refine ⟨kerd m, ?_⟩
    obtain ⟨f, fi, fs⟩ := key m 0 m (by omega)
    refine ⟨f.comp (δ0 m), ?_, ?_⟩
    · intro h
      obtain ⟨w, rfl⟩ := fs h
      obtain ⟨z, rfl⟩ := hδ0s m w
      exact ⟨z, rfl⟩
    · intro z
      constructor
      · intro h
        have h0 : δ0 m z = 0 := fi _ h
        obtain ⟨y, rfl⟩ := hexZ m z h0
        exact ⟨y, rfl⟩
      · rintro ⟨x, hx⟩
        rw [hd] at hx
        have := iinj _ _ _ hx
        subst this
        show f (δ0 m (π0 m x)) = 0
        rw [hdp, map_zero]


theorem OMA.p4 : (∀ (A₀ A₁ A₂ B₀ B₁ B₂ ZA ZB HA HB : Type)
      [AddCommGroup A₀] [AddCommGroup A₁] [AddCommGroup A₂]
      [AddCommGroup B₀] [AddCommGroup B₁] [AddCommGroup B₂]
      [AddCommGroup ZA] [AddCommGroup ZB]
      [AddCommGroup HA] [AddCommGroup HB]
      (dA0 : A₀ →+ A₁) (dA1 : A₁ →+ A₂)
      (dB0 : B₀ →+ B₁) (dB1 : B₁ →+ B₂)
      (e0 : A₀ ≃+ B₀) (e1 : A₁ ≃+ B₁) (e2 : A₂ ≃+ B₂)
      (ιA : ZA →+ A₁) (qA : ZA →+ HA)
      (ιB : ZB →+ B₁) (qB : ZB →+ HB),
      (∀ x, e1 (dA0 x) = dB0 (e0 x)) →
      (∀ y, e2 (dA1 y) = dB1 (e1 y)) →
      (∀ z₁ z₂, ιA z₁ = ιA z₂ → z₁ = z₂) →
      (∀ y, dA1 y = 0 ↔ ∃ z, ιA z = y) →
      (∀ h : HA, ∃ z : ZA, qA z = h) →
      (∀ z : ZA, qA z = 0 ↔ ∃ x : A₀, dA0 x = ιA z) →
      (∀ z₁ z₂, ιB z₁ = ιB z₂ → z₁ = z₂) →
      (∀ y, dB1 y = 0 ↔ ∃ z, ιB z = y) →
      (∀ h : HB, ∃ z : ZB, qB z = h) →
      (∀ z : ZB, qB z = 0 ↔ ∃ x : B₀, dB0 x = ιB z) →
      ∃ R : HA → HB → Prop,
        (∀ hA, ∃! hB, R hA hB) ∧
        (∀ hB, ∃! hA, R hA hB) ∧
        (R 0 0) ∧
        (∀ hA₁ hA₂ hB₁ hB₂, R hA₁ hB₁ → R hA₂ hB₂ → R (hA₁ + hA₂) (hB₁ + hB₂))) := by
  intro A₀ A₁ A₂ B₀ B₁ B₂ ZA ZB HA HB _ _ _ _ _ _ _ _ _ _ dA0 dA1 dB0 dB1 e0 e1 e2 ιA qA ιB qB
    hd0 hd1 iAinj kerA qAs qAker iBinj kerB qBs qBker
  have fi : ∀ zA, ∃ zB, ιB zB = e1 (ιA zA) := by
    intro zA
    exact (kerB _).mp (by rw [← hd1, (kerA _).mpr ⟨zA, rfl⟩, map_zero])
  have fii : ∀ zB, ∃ zA, e1 (ιA zA) = ιB zB := by
    intro zB
    have h0 : dA1 (e1.symm (ιB zB)) = 0 := by
      apply e2.injective
      rw [hd1, AddEquiv.apply_symm_apply, map_zero, (kerB _).mpr ⟨zB, rfl⟩]
    obtain ⟨zA, hz⟩ := (kerA _).mp h0
    exact ⟨zA, by rw [hz, AddEquiv.apply_symm_apply]⟩
  have wd : ∀ zA zA' zB zB', e1 (ιA zA) = ιB zB → e1 (ιA zA') = ιB zB' →
      (qA zA = qA zA' ↔ qB zB = qB zB') := by
    intro zA zA' zB zB' h1 h2
    constructor
    · intro h
      have : qA (zA - zA') = 0 := by rw [map_sub, h, sub_self]
      obtain ⟨x, hx⟩ := (qAker _).mp this
      have : qB (zB - zB') = 0 := (qBker _).mpr ⟨e0 x, by
        rw [← hd0, hx]; simp only [map_sub, h1, h2]⟩
      rwa [map_sub, sub_eq_zero] at this
    · intro h
      have : qB (zB - zB') = 0 := by rw [map_sub, h, sub_self]
      obtain ⟨x, hx⟩ := (qBker _).mp this
      have : qA (zA - zA') = 0 := (qAker _).mpr ⟨e0.symm x, by
        apply e1.injective
        rw [hd0, AddEquiv.apply_symm_apply, hx]; simp only [map_sub, h1, h2]⟩
      rwa [map_sub, sub_eq_zero] at this
  refine ⟨fun hA hB => ∃ zA zB, qA zA = hA ∧ qB zB = hB ∧ e1 (ιA zA) = ιB zB, ?_, ?_, ?_, ?_⟩
  · intro hA
    obtain ⟨zA, rfl⟩ := qAs hA
    obtain ⟨zB, hz⟩ := fi zA
    refine ⟨qB zB, ⟨zA, zB, rfl, rfl, hz.symm⟩, ?_⟩
    rintro hB' ⟨zA', zB', hqA, rfl, he⟩
    exact (wd zA' zA zB' zB he hz.symm).mp hqA
  · intro hB
    obtain ⟨zB, rfl⟩ := qBs hB
    obtain ⟨zA, hz⟩ := fii zB
    refine ⟨qA zA, ⟨zA, zB, rfl, rfl, hz⟩, ?_⟩
    rintro hA' ⟨zA', zB', rfl, hqB, he⟩
    exact (wd zA' zA zB' zB he hz).mpr hqB
  · exact ⟨0, 0, map_zero _, map_zero _, by simp⟩
  · rintro _ _ _ _ ⟨a1, b1, rfl, rfl, h1⟩ ⟨a2, b2, rfl, rfl, h2⟩
    exact ⟨a1 + a2, b1 + b2, map_add _ _ _, map_add _ _ _, by simp only [map_add, h1, h2]⟩

theorem OMA.solution : type_of% @OMA.S_mo_270587.main := by
  exact ⟨OMA.p1, OMA.p2, OMA.p3, OMA.p4⟩
