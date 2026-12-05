import OMAStatements.S_mo_154427
import Mathlib
open OMA.S_mo_154427
noncomputable section
private theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity
private theorem mesh_zero : mesh 0 = 1 := by simp [mesh]
private theorem mesh_succ (n : ℕ) : mesh (n+1) = mesh n / 2 := by
  unfold mesh
  push_cast
  rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num [div_eq_mul_inv]
private theorem lipdist {X : Type} [MetricSpace X] (f : Lip X) (x y : X) :
    |f.1 x - f.1 y| ≤ dist x y := by
  simpa [Real.dist_eq] using f.property.1.dist_le_mul x y
private theorem propagate {X : Type} [MetricSpace X] (f g : Lip X) (x y : X)
    {a b : ℝ} (h : |f.1 y - g.1 y| ≤ a) (hxy : dist x y ≤ b) :
    |f.1 x - g.1 x| ≤ a + 2*b := by
  have h₁ := lipdist f x y
  have h₂ := lipdist g x y
  rw [abs_le] at h h₁ h₂ ⊢
  constructor <;> linarith [h.1, h.2, h₁.1, h₁.2, h₂.1, h₂.2]
private def digit (a m : ℝ) : ZMod 8 := (⌊a / m⌋ : ℤ)
private theorem digit_close {a b m : ℝ} (hm : 0 < m) (hab : |a-b| ≤ 6*m)
    (h : digit a m = digit b m) : |a-b| ≤ m := by
  let A := ⌊a/m⌋
  let B := ⌊b/m⌋
  have ha : (A : ℝ) ≤ a/m := Int.floor_le _
  have ha' : a/m < (A : ℝ)+1 := Int.lt_floor_add_one _
  have hb : (B : ℝ) ≤ b/m := Int.floor_le _
  have hb' : b/m < (B : ℝ)+1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hm] at ha hb
  rw [div_lt_iff₀ hm] at ha' hb'
  rw [abs_le] at hab ⊢
  have h₁ : (A : ℝ) - B < 7 := by
    have hh : m * ((A : ℝ) - B) < m * 7 := by nlinarith [hab.2, ha, hb']
    exact lt_of_mul_lt_mul_left hh (le_of_lt hm)
  have h₂ : -7 < (A : ℝ) - B := by
    have hh : m * (-7) < m * ((A : ℝ) - B) := by nlinarith [hab.1, ha', hb]
    exact lt_of_mul_lt_mul_left hh (le_of_lt hm)
  have h₁' : A - B < 7 := by exact_mod_cast h₁
  have h₂' : -7 < A - B := by exact_mod_cast h₂
  have hd : (8 : ℤ) ∣ A - B := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (A - B) 8).mp
    push_cast
    exact sub_eq_zero.mpr h
  obtain ⟨k, hk⟩ := hd
  have e : A = B := by omega
  rw [e] at ha ha'
  constructor <;> nlinarith
private theorem multicode {X : Type} [MetricSpace X] (s : ℕ → Finset X) (n : ℕ)
    (hs : ∀ i ≤ n, BaseCover (mesh i) (s i)) :
    ∃ (C : Type) (_ : Fintype C) (code : Lip X → C),
      Fintype.card C ≤ 8 ^ (∑ i ∈ Finset.range (n+1), (s i).card) ∧
      ∀ f g, code f = code g → ∀ x ∈ s n, |f.1 x-g.1 x| ≤ mesh n := by
  classical
  induction n with
  | zero =>
      refine ⟨(s 0 → ZMod 8), inferInstance, fun f x => digit (f.1 x) (mesh 0), ?_, ?_⟩
      · simp [Fintype.card_fun, ZMod.card]
      · intro f g h x hx
        refine digit_close (mesh_pos 0) ?_ (congrFun h (⟨x,hx⟩ : s 0))
        rw [mesh_zero, abs_le]
        have hf := f.property.2 x
        have hg := g.property.2 x
        exact ⟨by linarith [hf.1, hg.2], by linarith [hf.2, hg.1]⟩
  | succ n ih =>
      obtain ⟨C, inst, code, hc, hcode⟩ := ih (fun i hi => hs i (by omega))
      letI : Fintype C := inst
      refine ⟨C × (s (n+1) → ZMod 8), inferInstance,
        fun f => (code f, fun x => digit (f.1 x) (mesh (n+1))), ?_, ?_⟩
      · rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_coe,
          Finset.sum_range_succ, pow_add]
        exact Nat.mul_le_mul_right _ hc
      · intro f g h x hx
        obtain ⟨y,hy,hxy⟩ := hs n (by omega) x
        refine digit_close (mesh_pos (n+1)) ?_ (congrFun (congrArg Prod.snd h) (⟨x,hx⟩ : s (n+1)))
        have hp := propagate f g x y (hcode f g (congrArg Prod.fst h) y hy) hxy
        rw [mesh_succ]
        linarith
private theorem upper {X : Type} [MetricSpace X] (n : ℕ) (s : ℕ → Finset X)
    (hs : ∀ i ≤ n, BaseCover (mesh i) (s i)) :
    FunCover (X:=X) (3 * mesh n) (8 ^ (∑ i ∈ Finset.range (n+1), (s i).card)) := by
  classical
  obtain ⟨C, inst, code, hc, hcode⟩ := multicode s n hs
  letI : Fintype C := inst
  let used := Finset.univ.filter (fun c : C => ∃ f, code f = c)
  have hused (c : used) : ∃ f, code f = c.1 := (Finset.mem_filter.mp c.2).2
  let rep (c : used) := (hused c).choose
  refine ⟨used.attach.image rep, ?_, ?_⟩
  · calc
      _ ≤ used.attach.card := Finset.card_image_le
      _ = used.card := Finset.card_attach
      _ ≤ Finset.univ.card := Finset.card_filter_le _ _
      _ ≤ _ := by simpa using hc
  · intro f
    let c : used := ⟨code f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨f,rfl⟩⟩⟩
    refine ⟨rep c, Finset.mem_image.mpr ⟨c, by simp, rfl⟩, ?_⟩
    intro x
    obtain ⟨y,hy,hxy⟩ := hs n le_rfl x
    have h := propagate f (rep c) x y (hcode f (rep c) (hused c).choose_spec.symm y hy) hxy
    linarith
private theorem doubling {X : Type} [MetricSpace X] [Nonempty X]
    (hdiam : ∀ x y : X, dist x y ≤ 1) (K : ℕ) (hK : 2 ≤ K)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → ∃ s : Finset X, s.card ≤ K ∧
      ∀ y : X, dist y x ≤ r → ∃ z ∈ s, dist y z ≤ r / 2) :
    ∀ n : ℕ, FunCover (X:=X) (3 * mesh n) (8 ^ (2 * K ^ n)) := by
  classical
  have nets (n : ℕ) : ∃ s : Finset X, BaseCover (mesh n) s ∧ s.card ≤ K^n := by
    induction n with
    | zero =>
      let x : X := Classical.choice ‹Nonempty X›
      exact ⟨{x}, fun y => ⟨x, by simp, by simpa [mesh_zero] using hdiam y x⟩, by simp⟩
    | succ n ih =>
      obtain ⟨s, hs, hcard⟩ := ih
      choose a ha hcov using fun x => hD x (mesh n) (mesh_pos n)
      refine ⟨s.biUnion a, ?_, ?_⟩
      · intro y
        obtain ⟨x,hx,hxy⟩ := hs y
        obtain ⟨z,hz,hyz⟩ := hcov x y hxy
        exact ⟨z, Finset.mem_biUnion.mpr ⟨x,hx,hz⟩, by simpa [mesh_succ] using hyz⟩
      · calc
          (s.biUnion a).card ≤ ∑ x ∈ s, (a x).card := Finset.card_biUnion_le
          _ ≤ ∑ x ∈ s, K := Finset.sum_le_sum fun x _ => ha x
          _ = s.card * K := by simp
          _ ≤ K^(n+1) := by rw [pow_succ]; exact Nat.mul_le_mul_right _ hcard
  choose s hs hcard using nets
  have geom (n : ℕ) : (∑ i ∈ Finset.range (n+1), K^i) + 1 ≤ 2*K^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h := Nat.mul_le_mul_right (K^n) hK
      rw [← pow_succ'] at h
      omega
  intro n
  obtain ⟨t, ht, hcov⟩ := upper n s (fun i _ => hs i)
  refine ⟨t, ht.trans (Nat.pow_le_pow_right (by decide) ?_), hcov⟩
  have h := Finset.sum_le_sum (s := Finset.range (n+1)) (fun i _ => hcard i)
  have hg := geom n
  omega
private theorem lower {X : Type} [MetricSpace X] (r : ℝ) (t : Finset X)
    (hr : 0 < r) (hr1 : 3*r ≤ 1)
    (ht : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → 3*r ≤ dist x y) :
    ¬ ∃ M : ℕ, M < 2 ^ t.card ∧ FunCover (X:=X) r M := by
  classical
  let cone (x : X) (o : Option X) := o.elim (0 : ℝ) (fun y => max 0 (3*r-dist x y))
  let f (u : Finset X) (x : X) := u.insertNone.sup' Finset.insertNone_nonempty (cone x)
  have fe (u : Finset X) (x : X) : 0 ≤ f u x ∧ f u x ≤ 3*r := by
    constructor
    · exact Finset.le_sup' (cone x) Finset.none_mem_insertNone
    · apply Finset.sup'_le
      intro o ho
      cases o with
      | none => exact (by positivity : 0 ≤ 3*r)
      | some y => exact max_le (by positivity) (by linarith [dist_nonneg (x := x) (y := y)])
  have fl (u : Finset X) : LipschitzWith 1 (f u) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    have one (a b : X) : f u a ≤ f u b + dist a b := by
      apply Finset.sup'_le
      intro o ho
      have h : cone b o ≤ f u b := Finset.le_sup' _ ho
      cases o with
      | none => exact (show 0 ≤ f u b + dist a b by linarith [(fe u b).1, dist_nonneg (x := a) (y := b)])
      | some z =>
        apply max_le
        · linarith [(fe u b).1, dist_nonneg (x := a) (y := b)]
        · have hz : 3*r-dist b z ≤ f u b := (le_max_right _ _).trans h
          linarith [dist_triangle b a z, dist_comm b a]
    rw [abs_le]
    constructor <;> linarith [one x y, one y x, dist_comm x y]
  let F (u : Finset X) : Lip X := ⟨f u, fl u, fun x => ⟨by linarith [(fe u x).1], (fe u x).2.trans hr1⟩⟩
  have high (u : Finset X) (x : X) (hx : x ∈ u) : f u x = 3*r := by
    apply le_antisymm (fe u x).2
    have h : cone x (some x) ≤ f u x := Finset.le_sup' _ (show some x ∈ u.insertNone by simpa)
    simpa [cone, max_eq_right (show 0 ≤ 3*r by positivity)] using h
  have low (u : Finset X) (hu : u ⊆ t) (x : X) (hxt : x ∈ t) (hx : x ∉ u) : f u x = 0 := by
    apply le_antisymm _ (fe u x).1
    apply Finset.sup'_le
    intro o ho
    cases o with
    | none => rfl
    | some y =>
      have hy : y ∈ u := by simpa using ho
      have hxy : x ≠ y := fun e => hx (e ▸ hy)
      exact max_le le_rfl (by linarith [ht x hxt y (hu hy) hxy])
  rintro ⟨M,hM,S,hS,hcov⟩
  choose g hg hclose using fun u : t.powerset => hcov (F u.1)
  have inj : Function.Injective g := by
    intro u v huv
    apply Subtype.ext
    have sub (a b : t.powerset) (e : g a = g b) : a.1 ⊆ b.1 := by
      intro x hx
      by_contra hnx
      have ha : a.1 ⊆ t := Finset.mem_powerset.mp a.2
      have hb : b.1 ⊆ t := Finset.mem_powerset.mp b.2
      have h₁ := hclose a x
      have h₂ := hclose b x
      change |f a.1 x - (g a).1 x| ≤ r at h₁
      change |f b.1 x - (g b).1 x| ≤ r at h₂
      rw [high _ _ hx, abs_le] at h₁
      rw [low _ hb _ (ha hx) hnx, ← e, abs_le] at h₂
      linarith [h₁.2, h₂.1]
    exact Finset.Subset.antisymm (sub u v huv) (sub v u huv.symm)
  have h := Fintype.card_le_of_injective (fun u : t.powerset => (⟨g u, hg u⟩ : S)) (fun a b e => inj (congrArg Subtype.val e))
  simp only [Fintype.card_coe, Finset.card_powerset] at h
  omega

theorem OMA.solution : type_of% @OMA.S_mo_154427.main := by
  intro X _ _ hdiam
  exact ⟨upper, doubling hdiam, lower⟩
