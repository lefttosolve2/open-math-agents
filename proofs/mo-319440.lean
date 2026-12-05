import OMAStatements.S_mo_319440
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319440.main := by
  intro A V _ _ _ _ g hsym d b hd1 hd2 hd3 hd4 hb1 hb2 hb3
  -- one half
  obtain ⟨h, h2⟩ : ∃ h : A, 2 * h = 1 := by
    refine ⟨algebraMap ℂ A (1/2), ?_⟩
    have h0 : (algebraMap ℂ A 2) * algebraMap ℂ A (1/2) = 1 := by
      rw [← map_mul]; norm_num
    rwa [map_ofNat] at h0
  -- derived rules for b
  have hb1' : ∀ x y z, b x (y + z) = b x y + b x z := by
    intro x y z
    rw [hb2 x (y+z), hb1, hb2 y x, hb2 z x]; abel
  have hb3' : ∀ (f : A) x y, b x (f • y) = f • b x y + d x f • y := by
    intro f x y
    rw [hb2 x (f • y), hb3, hb2 y x]; simp only [smul_neg]; abel
  -- scalar forms
  have gadd1 : ∀ x y z, g (x + y) z = g x z + g y z := by intro x y z; simp
  have gadd2 : ∀ x y z, g x (y + z) = g x y + g x z := by intro x y z; simp
  have gsmul1 : ∀ (f : A) x z, g (f • x) z = f * g x z := by intro f x z; simp
  have gsmul2 : ∀ (f : A) x z, g x (f • z) = f * g x z := by intro f x z; simp
  have gsub1 : ∀ x y z, g (x - y) z = g x z - g y z := by intro x y z; simp
  have gb3 : ∀ (f : A) x y z, g (b (f • x) y) z = f * g (b x y) z - d y f * g x z := by
    intro f x y z; rw [hb3]; simp
  have gb3' : ∀ (f : A) x y z, g (b x (f • y)) z = f * g (b x y) z + d x f * g y z := by
    intro f x y z; rw [hb3']; simp
  have gb1 : ∀ x y z w, g (b (x + y) z) w = g (b x z) w + g (b y z) w := by
    intro x y z w; rw [hb1]; simp
  have gb1' : ∀ x y z w, g (b x (y + z)) w = g (b x y) w + g (b x z) w := by
    intro x y z w; rw [hb1']; simp
  have gb2 : ∀ x y z, g (b x y) z = - g (b y x) z := by
    intro x y z; rw [hb2 x y]; simp
  have hext : ∀ u v : V, (∀ z, g u z = g v z) → u = v :=
    fun u v huv => g.injective (LinearMap.ext huv)
  -- Koszul expression
  obtain ⟨K, hK⟩ : ∃ K : V → V → V → A, ∀ x y z, K x y z =
      d x (g y z) + d y (g x z) - d z (g x y) + g (b x y) z - g (b x z) y - g (b y z) x :=
    ⟨_, fun _ _ _ => rfl⟩
  have Kadd3 : ∀ x y z z', K x y (z + z') = K x y z + K x y z' := by
    intro x y z z'
    simp only [hK, gadd2, gadd1, hd3, hd1, gb1, gb1']; ring
  have Ksmul3 : ∀ (f : A) x y z, K x y (f • z) = f * K x y z := by
    intro f x y z
    simp only [hK, gsmul2, gsmul1, hd4, hd2, gb3, gb3']
    rw [hsym z y, hsym z x]; ring
  have Kadd1 : ∀ x x' y z, K (x + x') y z = K x y z + K x' y z := by
    intro x x' y z
    simp only [hK, gadd2, gadd1, hd3, hd1, gb1, gb1']; ring
  have Kadd2 : ∀ x y y' z, K x (y + y') z = K x y z + K x y' z := by
    intro x y y' z
    simp only [hK, gadd2, gadd1, hd3, hd1, gb1, gb1']; ring
  have Ksmul1 : ∀ (f : A) x y z, K (f • x) y z = f * K x y z := by
    intro f x y z
    simp only [hK, gsmul2, gsmul1, hd4, hd2, gb3, gb3']; ring
  have Ksmul2 : ∀ (f : A) x y z, K x (f • y) z = f * K x y z + 2 * (d x f * g y z) := by
    intro f x y z
    simp only [hK, gsmul2, gsmul1, hd4, hd2, gb3, gb3']
    rw [hsym y x]; ring
  have Ktor : ∀ x y z, K x y z - K y x z = 2 * g (b x y) z := by
    intro x y z
    simp only [hK]
    rw [hsym y x, gb2 y x z]; ring
  have Kmet : ∀ x y z, K x y z + K x z y = 2 * d x (g y z) := by
    intro x y z
    simp only [hK]
    rw [hsym z y, gb2 z y x]; ring
  -- the connection
  obtain ⟨C, hC⟩ : ∃ C : V → V → V, ∀ x y z, g (C x y) z = h * K x y z := by
    let φ : V → V → Module.Dual A V := fun x y =>
      { toFun := fun z => h * K x y z
        map_add' := fun z z' => by
          show h * K x y (z + z') = h * K x y z + h * K x y z'
          rw [Kadd3]; ring
        map_smul' := fun f z => by
          show h * K x y (f • z) = f * (h * K x y z)
          rw [Ksmul3]; ring }
    refine ⟨fun x y => g.symm (φ x y), fun x y z => ?_⟩
    show g (g.symm (φ x y)) z = h * K x y z
    rw [LinearEquiv.apply_symm_apply]; rfl
  refine ⟨C, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun C' hC' => ?_⟩
  · intro x y z
    apply hext; intro w
    rw [gadd1, hC, hC, hC, Kadd1]; ring
  · intro f x y
    apply hext; intro w
    rw [gsmul1, hC, hC, Ksmul1]; ring
  · intro x y z
    apply hext; intro w
    rw [gadd1, hC, hC, hC, Kadd2]; ring
  · intro f x y
    apply hext; intro w
    rw [gadd1, gsmul1, gsmul1, hC, hC, Ksmul2]
    linear_combination (d x f * g y w) * h2
  · intro x y
    apply hext; intro w
    rw [gsub1, hC, hC]
    linear_combination h * Ktor x y w + (g (b x y) w) * h2
  · intro x y z
    rw [hsym y (C x z), hC, hC]
    linear_combination -h * Kmet x y z - (d x (g y z)) * h2
  · obtain ⟨-, -, -, -, t, m⟩ := hC'
    funext x y
    apply hext; intro z
    rw [hC]
    have m1 := m x y z
    have m2 := m y x z
    have m3 := m z x y
    have t1 : g (C' x y) z - g (C' y x) z = g (b x y) z := by rw [← gsub1, t]
    have t2 : g (C' x z) y - g (C' z x) y = g (b x z) y := by rw [← gsub1, t]
    have t3 : g (C' y z) x - g (C' z y) x = g (b y z) x := by rw [← gsub1, t]
    have s1 := hsym y (C' x z)
    have s2 := hsym x (C' y z)
    have s3 := hsym x (C' z y)
    have key : 2 * g (C' x y) z = K x y z := by
      rw [hK]
      linear_combination -m1 - m2 + m3 + t1 - t2 - t3 - s1 - s2 + s3
    linear_combination h * key - (g (C' x y) z) * h2
