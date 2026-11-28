import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R3.H2.R3.H1` via Sweepline Melchior Inequality

We prove Melchior's inequality `(linesWithPointsFor 4 T).ncard ≤ (linesWithPointsFor 2 T).ncard`
for any finite planar set `T` with `5 ≤ T.card` and `NonCollinearFor 5 T`, purely
combinatorially via a horizontal shear, parabolic duality, and a vertical sweepline across
vertex `x`-coordinates.
-/

noncomputable section

namespace Erdos101MelchiorSweep

open EuclideanGeometry
open scoped Classical

private def lineVal {m : ℕ} (a b : Fin m → ℝ) (i : Fin m) (x : ℝ) : ℝ := a i * x + b i

private def interX {m : ℕ} (a b : Fin m → ℝ) (i j : Fin m) : ℝ := (b j - b i) / (a i - a j)

private def interPt {m : ℕ} (a b : Fin m → ℝ) (i j : Fin m) : ℝ × ℝ :=
  (interX a b i j, lineVal a b i (interX a b i j))

private lemma lineVal_diff {m : ℕ} (a b : Fin m → ℝ) (ha : StrictMono a)
    {i j : Fin m} (hij : i ≠ j) (x : ℝ) :
    lineVal a b j x - lineVal a b i x = (a j - a i) * (x - interX a b i j) := by
  have hne : a i - a j ≠ 0 := sub_ne_zero.mpr (ha.injective.ne hij)
  unfold lineVal interX
  field_simp [hne]
  ring

private lemma lineVal_interX_eq {m : ℕ} (a b : Fin m → ℝ) (ha : StrictMono a)
    {i j : Fin m} (hij : i ≠ j) :
    lineVal a b i (interX a b i j) = lineVal a b j (interX a b i j) := by
  have h := lineVal_diff a b ha hij (interX a b i j)
  simp only [sub_self, mul_zero] at h
  linarith

private lemma lineVal_eq_iff {m : ℕ} (a b : Fin m → ℝ) (ha : StrictMono a)
    {i j : Fin m} (hij : i ≠ j) (x : ℝ) :
    lineVal a b i x = lineVal a b j x ↔ x = interX a b i j := by
  have h := lineVal_diff a b ha hij x
  have hne : a j - a i ≠ 0 := sub_ne_zero.mpr (ha.injective.ne hij.symm)
  constructor
  · intro heq
    have hmul : (a j - a i) * (x - interX a b i j) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact absurd h1 hne
    · linarith
  · rintro rfl
    simp only [sub_self, mul_zero] at h
    linarith

private lemma lineVal_lt_of_lt_interX {m : ℕ} (a b : Fin m → ℝ) (ha : StrictMono a)
    {i j : Fin m} (hij : i < j) {x : ℝ} (hx : x < interX a b i j) :
    lineVal a b j x < lineVal a b i x := by
  have h := lineVal_diff a b ha hij.ne x
  have hmul : (a j - a i) * (x - interX a b i j) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr (ha hij)) (sub_neg.mpr hx)
  linarith

private lemma lineVal_lt_of_interX_lt {m : ℕ} (a b : Fin m → ℝ) (ha : StrictMono a)
    {i j : Fin m} (hij : i < j) {x : ℝ} (hx : interX a b i j < x) :
    lineVal a b i x < lineVal a b j x := by
  have h := lineVal_diff a b ha hij.ne x
  have hmul : 0 < (a j - a i) * (x - interX a b i j) :=
    mul_pos (sub_pos.mpr (ha hij)) (sub_pos.mpr hx)
  linarith

private def verts {m : ℕ} (a b : Fin m → ℝ) : Finset (ℝ × ℝ) :=
  ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2)).image
    (fun p => interPt a b p.1 p.2)

private def vdeg {m : ℕ} (a b : Fin m → ℝ) (v : ℝ × ℝ) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => lineVal a b i v.1 = v.2)).card

private lemma mem_verts_iff {m : ℕ} (a b : Fin m → ℝ) (ha : StrictMono a) (v : ℝ × ℝ) :
    v ∈ verts a b ↔ 2 ≤ vdeg a b v := by
  constructor
  · intro hv
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hv
    have hlt : i < j := (Finset.mem_filter.mp hij).2
    have hsub : ({i, j} : Finset (Fin m)) ⊆
        Finset.univ.filter (fun k : Fin m => lineVal a b k (interPt a b i j).1 = (interPt a b i j).2) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
      rcases hk with rfl | rfl
      · rfl
      · exact (lineVal_interX_eq a b ha hlt.ne).symm
    exact (Finset.card_pair hlt.ne) ▸ Finset.card_le_card hsub
  · intro hdeg
    have h1lt : 1 < (Finset.univ.filter (fun i : Fin m => lineVal a b i v.1 = v.2)).card := by
      unfold vdeg at hdeg; omega
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h1lt
    have hi' : lineVal a b i v.1 = v.2 := (Finset.mem_filter.mp hi).2
    have hj' : lineVal a b j v.1 = v.2 := (Finset.mem_filter.mp hj).2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hx : v.1 = interX a b i j := (lineVal_eq_iff a b ha hlt.ne v.1).mp (hi'.trans hj'.symm)
      have hv : interPt a b i j = v := Prod.ext hx.symm (by dsimp [interPt]; rw [← hx, hi'])
      exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hv⟩
    · have hx : v.1 = interX a b j i := (lineVal_eq_iff a b ha hgt.ne v.1).mp (hj'.trans hi'.symm)
      have hv : interPt a b j i = v := Prod.ext hx.symm (by dsimp [interPt]; rw [← hx, hj'])
      exact Finset.mem_image.mpr ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hv⟩

private lemma interX_mem_fst_verts {m : ℕ} (a b : Fin m → ℝ) (ha : StrictMono a)
    {i j : Fin m} (hij : i ≠ j) :
    interX a b i j ∈ (verts a b).image Prod.fst := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact Finset.mem_image.mpr ⟨interPt a b i j,
      Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩, rfl⟩
  · have hsym : interX a b i j = interX a b j i :=
      (lineVal_eq_iff a b ha hgt.ne (interX a b i j)).mp (lineVal_interX_eq a b ha hij).symm
    rw [hsym]
    exact Finset.mem_image.mpr ⟨interPt a b j i,
      Finset.mem_image.mpr ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, rfl⟩, rfl⟩

private lemma monotone_comp_perm_eq {m : ℕ} {f : Fin m → ℝ} {p q : Equiv.Perm (Fin m)}
    (hp : Monotone (f ∘ p)) (hq : Monotone (f ∘ q)) (k : Fin m) :
    f (p k) = f (q k) := by
  by_contra hne
  have hle_card : ∀ (y : ℝ),
      (Finset.univ.filter (fun j : Fin m => f (p j) ≤ y)).card =
      (Finset.univ.filter (fun j : Fin m => f (q j) ≤ y)).card := by
    intro y
    have e1 : (Finset.univ.filter (fun j : Fin m => f (p j) ≤ y)).card =
        (Finset.univ.filter (fun i : Fin m => f i ≤ y)).card := by
      refine Finset.card_bij (fun j _ => p j) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      · intro j₁ _ j₂ _ h; exact p.injective h
      · intro i hi; exact ⟨p.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hi).2⟩, by simp⟩
    have e2 : (Finset.univ.filter (fun j : Fin m => f (q j) ≤ y)).card =
        (Finset.univ.filter (fun i : Fin m => f i ≤ y)).card := by
      refine Finset.card_bij (fun j _ => q j) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      · intro j₁ _ j₂ _ h; exact q.injective h
      · intro i hi; exact ⟨q.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hi).2⟩, by simp⟩
    exact e1.trans e2.symm
  have hcontrad : ∀ {p₁ p₂ : Equiv.Perm (Fin m)}, Monotone (f ∘ p₁) → Monotone (f ∘ p₂) →
      (Finset.univ.filter (fun j : Fin m => f (p₁ j) ≤ f (p₁ k))).card =
        (Finset.univ.filter (fun j : Fin m => f (p₂ j) ≤ f (p₁ k))).card →
      f (p₁ k) < f (p₂ k) → False := by
    intro p₁ p₂ hp₁ hp₂ hceq hlt
    have hge : k.1 + 1 ≤ (Finset.univ.filter (fun j : Fin m => f (p₁ j) ≤ f (p₁ k))).card := by
      have hsub : (Finset.univ.filter (fun j : Fin m => j ≤ k)) ⊆
          Finset.univ.filter (fun j : Fin m => f (p₁ j) ≤ f (p₁ k)) :=
        fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₁ (Finset.mem_filter.mp hj).2⟩
      have hcard_le : (Finset.univ.filter (fun j : Fin m => j ≤ k)).card = k.1 + 1 := by
        have hbij : (Finset.univ.filter (fun j : Fin m => j ≤ k)).card = (Finset.range (k.1 + 1)).card := by
          refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
          · intro j hj; have hjk : j.1 ≤ k.1 := (Finset.mem_filter.mp hj).2; exact Finset.mem_range.mpr (by omega)
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro n hn; have hn' := Finset.mem_range.mp hn
            exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show n ≤ k.1 by omega⟩, rfl⟩
        simpa using hbij
      exact hcard_le ▸ Finset.card_le_card hsub
    have hlt_card : (Finset.univ.filter (fun j : Fin m => f (p₂ j) ≤ f (p₁ k))).card ≤ k.1 := by
      have hsub : Finset.univ.filter (fun j : Fin m => f (p₂ j) ≤ f (p₁ k)) ⊆
          Finset.univ.filter (fun j : Fin m => j < k) := by
        intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hnot
        have h2 : f (p₂ k) ≤ f (p₂ j) := hp₂ (le_of_not_gt hnot)
        have h1 : f (p₂ j) ≤ f (p₁ k) := (Finset.mem_filter.mp hj).2
        linarith
      have hcard_lt : (Finset.univ.filter (fun j : Fin m => j < k)).card = k.1 := by
        have hbij : (Finset.univ.filter (fun j : Fin m => j < k)).card = (Finset.range k.1).card := by
          refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
          · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro n hn; have hn' := Finset.mem_range.mp hn
            exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
        simpa using hbij
      exact (Finset.card_le_card hsub).trans_eq hcard_lt
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hcontrad hp hq (hle_card (f (p k))) hlt
  · exact hcontrad hq hp (hle_card (f (q k))).symm hgt

private lemma exists_strictMono_perm {m : ℕ} (f : Fin m → ℝ) (hf : Function.Injective f) :
    ∃ p : Equiv.Perm (Fin m), StrictMono (f ∘ p) := by
  let S : Finset ℝ := Finset.univ.image f
  have hcard : S.card = m := by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  let iso : Fin m ≃o S := S.orderIsoOfFin hcard
  have hmem : ∀ k : Fin m, ∃ i : Fin m, f i = (iso k).1 := fun k =>
    let ⟨i, _, hi⟩ := Finset.mem_image.mp (iso k).2; ⟨i, hi⟩
  choose g hg using hmem
  have hginj : Function.Injective g := fun k₁ k₂ heq =>
    iso.injective (Subtype.ext ((hg k₁).symm.trans ((congrArg f heq).trans (hg k₂))))
  refine ⟨Equiv.ofBijective g ⟨hginj, Finite.injective_iff_surjective.mp hginj⟩, fun k₁ k₂ hlt => ?_⟩
  change f (g k₁) < f (g k₂)
  rw [hg k₁, hg k₂]
  exact iso.strictMono hlt

private lemma perm_eq_of_strictMono {m : ℕ} {f : Fin m → ℝ} {p q : Equiv.Perm (Fin m)}
    (hp : StrictMono (f ∘ p)) (hq : StrictMono (f ∘ q)) : p = q := by
  ext k
  have hfeq := monotone_comp_perm_eq hp.monotone hq.monotone k
  have hfinj : Function.Injective f := fun i j hij =>
    p.symm.injective (hp.injective (by simpa using hij))
  exact congrArg Fin.val (hfinj hfeq)

private lemma bool_sweep_count {R : ℕ} (B : Fin (R + 1) → Bool)
    (h0 : B 0 = false) (hR : B (Fin.last R) = true) :
    (Finset.univ.filter (fun r : Fin R => B r.castSucc = false ∧ B r.succ = true)).card =
    (Finset.univ.filter (fun r : Fin R => B r.castSucc = true ∧ B r.succ = false)).card + 1 := by
  have hgen : ∀ n : ℕ, ∀ B : Fin (n + 1) → Bool,
      (∑ r : Fin n, if B r.castSucc = false ∧ B r.succ = true then (1 : ℤ) else 0) -
      (∑ r : Fin n, if B r.castSucc = true ∧ B r.succ = false then (1 : ℤ) else 0) =
      (if B (Fin.last n) = true then 1 else 0) - (if B 0 = true then 1 else 0) := by
    intro n
    induction n with
    | zero => intro B; simp
    | succ n ih =>
      intro B
      let B' : Fin (n + 1) → Bool := fun i => B i.castSucc
      have hih := ih B'
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have h0' : B' 0 = B 0 := rfl
      have hlast' : B' (Fin.last n) = B (Fin.last n).castSucc := rfl
      rw [h0', hlast'] at hih
      have hsuc : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
      have hstep :
          (if B (Fin.last n).castSucc = false ∧ B (Fin.last n).succ = true then (1 : ℤ) else 0) -
          (if B (Fin.last n).castSucc = true ∧ B (Fin.last n).succ = false then (1 : ℤ) else 0) =
          (if B (Fin.last (n + 1)) = true then (1 : ℤ) else 0) -
          (if B (Fin.last n).castSucc = true then (1 : ℤ) else 0) := by
        rw [hsuc]
        cases B (Fin.last n).castSucc <;> cases B (Fin.last (n + 1)) <;> decide
      change (∑ r : Fin n, if B' r.castSucc = false ∧ B' r.succ = true then (1 : ℤ) else 0) + _ -
        ((∑ r : Fin n, if B' r.castSucc = true ∧ B' r.succ = false then (1 : ℤ) else 0) + _) = _
      linarith
  have h := hgen R B
  rw [h0, hR] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  have hc1 : ((Finset.univ.filter (fun r : Fin R => B r.castSucc = false ∧ B r.succ = true)).card : ℤ) =
      ∑ r : Fin R, if B r.castSucc = false ∧ B r.succ = true then (1 : ℤ) else 0 := by
    rw [Finset.card_filter]; push_cast; simp
  have hc2 : ((Finset.univ.filter (fun r : Fin R => B r.castSucc = true ∧ B r.succ = false)).card : ℤ) =
      ∑ r : Fin R, if B r.castSucc = true ∧ B r.succ = false then (1 : ℤ) else 0 := by
    rw [Finset.card_filter]; push_cast; simp
  omega

/-- Modular sweep data built from the arrangement `(a, b)`. -/
private lemma exists_sweep_data {m : ℕ} (hm : 3 ≤ m) (a b : Fin m → ℝ) (ha : StrictMono a) :
    ∃ (R : ℕ) (xCoord : Fin R → ℝ) (σ : Fin (R + 1) → Equiv.Perm (Fin m)),
      0 < R ∧
      StrictMono xCoord ∧
      (∀ x : ℝ, x ∈ (verts a b).image Prod.fst ↔ ∃ r : Fin R, xCoord r = x) ∧
      (∀ k : Fin m, σ 0 k = Fin.rev k) ∧
      (∀ k : Fin m, σ (Fin.last R) k = k) ∧
      (∀ r : Fin R, Monotone (fun k : Fin m => lineVal a b (σ r.castSucc k) (xCoord r))) ∧
      (∀ (r : Fin R) (k : Fin m),
        lineVal a b (σ r.succ k) (xCoord r) = lineVal a b (σ r.castSucc k) (xCoord r)) ∧
      (∀ (r : Fin R) {k₁ k₂ : Fin m}, k₁ < k₂ →
        lineVal a b (σ r.castSucc k₁) (xCoord r) = lineVal a b (σ r.castSucc k₂) (xCoord r) →
        σ r.castSucc k₂ < σ r.castSucc k₁) ∧
      (∀ (r : Fin R) {k₁ k₂ : Fin m}, k₁ < k₂ →
        lineVal a b (σ r.castSucc k₁) (xCoord r) = lineVal a b (σ r.castSucc k₂) (xCoord r) →
        σ r.succ k₁ < σ r.succ k₂) := by
  let Xset : Finset ℝ := (verts a b).image Prod.fst
  have hXne : Xset.Nonempty :=
    ⟨interX a b ⟨0, by omega⟩ ⟨1, by omega⟩,
      interX_mem_fst_verts a b ha (by intro h; have := congrArg Fin.val h; simp at this)⟩
  generalize hR_eq : Xset.card = R
  have hR : 0 < R := hR_eq ▸ Finset.card_pos.mpr hXne
  let xIso : Fin R ≃o Xset := Xset.orderIsoOfFin hR_eq
  let xCoord : Fin R → ℝ := fun r => (xIso r).1
  have hxStrict : StrictMono xCoord := fun _ _ h => xIso.strictMono h
  have hxMem : ∀ x : ℝ, x ∈ Xset ↔ ∃ r : Fin R, xCoord r = x := fun x =>
    ⟨fun hx => ⟨xIso.symm ⟨x, hx⟩, by simp [xCoord]⟩, fun ⟨r, hr⟩ => hr ▸ (xIso r).2⟩
  let t : Fin (R + 1) → ℝ := fun r =>
    if h0 : r.1 = 0 then xCoord ⟨0, hR⟩ - 1
    else if hR' : r.1 = R then xCoord ⟨R - 1, by omega⟩ + 1
    else (xCoord ⟨r.1 - 1, by omega⟩ + xCoord ⟨r.1, by omega⟩) / 2
  have ht_lt_x : ∀ r : Fin R, t r.castSucc < xCoord r := by
    intro r; have hrlt := r.2
    dsimp only [t, Fin.val_castSucc]
    by_cases h0 : r.1 = 0
    · rw [dif_pos h0]; have : r = ⟨0, hR⟩ := Fin.ext h0; rw [this]; linarith
    · rw [dif_neg h0, dif_neg (show r.1 ≠ R by omega)]
      have hlt : xCoord ⟨r.1 - 1, by omega⟩ < xCoord r := hxStrict (by show r.1 - 1 < r.1; omega)
      have hreq : (⟨r.1, by omega⟩ : Fin R) = r := Fin.ext rfl
      rw [hreq]; linarith
  have hx_lt_t : ∀ r : Fin R, xCoord r < t r.succ := by
    intro r; have hrlt := r.2
    dsimp only [t, Fin.val_succ]
    rw [dif_neg (show r.1 + 1 ≠ 0 by omega)]
    by_cases hlast : r.1 + 1 = R
    · rw [dif_pos hlast]
      have hxeq : xCoord r = xCoord ⟨R - 1, by omega⟩ := congrArg xCoord (Fin.ext (by dsimp; omega))
      linarith
    · rw [dif_neg hlast]
      have hlt : xCoord r < xCoord ⟨r.1 + 1, by omega⟩ := hxStrict (by show r.1 < r.1 + 1; omega)
      have hreq : (⟨r.1 + 1 - 1, by omega⟩ : Fin R) = r := Fin.ext (by simp)
      rw [hreq]; linarith
  have ht0_lt_all : ∀ s : Fin R, t 0 < xCoord s := fun s =>
    lt_of_lt_of_le (ht_lt_x ⟨0, hR⟩) (hxStrict.monotone (Nat.zero_le _))
  have hall_lt_tR : ∀ s : Fin R, xCoord s < t (Fin.last R) := by
    intro s; have hslt := s.2
    have h1 : xCoord s ≤ xCoord ⟨R - 1, by omega⟩ := hxStrict.monotone (by show s.1 ≤ R - 1; omega)
    have h2 : xCoord ⟨R - 1, by omega⟩ < t (Fin.last R) := by
      simpa [show (⟨R - 1, by omega⟩ : Fin R).succ = Fin.last R by ext; simp; omega] using
        hx_lt_t ⟨R - 1, by omega⟩
    linarith
  have hno_left : ∀ r s : Fin R, ¬ (t r.castSucc < xCoord s ∧ xCoord s < xCoord r) := by
    intro r s ⟨h1, h2⟩; have hrlt := r.2
    have hsr : s.1 < r.1 := Fin.lt_def.mp (hxStrict.lt_iff_lt.mp h2)
    have hle : xCoord s ≤ xCoord ⟨r.1 - 1, by omega⟩ := hxStrict.monotone (by show s.1 ≤ r.1 - 1; omega)
    have ht_eq : t r.castSucc = (xCoord ⟨r.1 - 1, by omega⟩ + xCoord r) / 2 := by
      dsimp only [t, Fin.val_castSucc]; rw [dif_neg (by omega), dif_neg (by omega)]
    have hlt : xCoord ⟨r.1 - 1, by omega⟩ < xCoord r := hxStrict (by show r.1 - 1 < r.1; omega)
    linarith
  have hno_right : ∀ r s : Fin R, ¬ (xCoord r < xCoord s ∧ xCoord s < t r.succ) := by
    intro r s ⟨h1, h2⟩; have hrlt := r.2; have hslt := s.2
    have hrs : r.1 < s.1 := Fin.lt_def.mp (hxStrict.lt_iff_lt.mp h1)
    have hge : xCoord ⟨r.1 + 1, by omega⟩ ≤ xCoord s := hxStrict.monotone (by show r.1 + 1 ≤ s.1; omega)
    have ht_eq : t r.succ = (xCoord r + xCoord ⟨r.1 + 1, by omega⟩) / 2 := by
      dsimp only [t, Fin.val_succ]; rw [dif_neg (by omega), dif_neg (by omega)]
      have hreq : (⟨r.1 + 1 - 1, by omega⟩ : Fin R) = r := Fin.ext (by simp)
      rw [hreq]
    have hlt : xCoord r < xCoord ⟨r.1 + 1, by omega⟩ := hxStrict (by show r.1 < r.1 + 1; omega)
    linarith
  have ht_not_mem : ∀ r : Fin (R + 1), t r ∉ Xset := by
    intro r hr; have hrlt := r.2
    obtain ⟨s, hs⟩ := (hxMem (t r)).mp hr
    by_cases h0 : r.1 = 0
    · have : r = 0 := Fin.ext h0; rw [this] at hs; linarith [ht0_lt_all s]
    · by_cases hR' : r.1 = R
      · have : r = Fin.last R := Fin.ext hR'; rw [this] at hs; linarith [hall_lt_tR s]
      · have hlt1 : t r < xCoord ⟨r.1, by omega⟩ := by
          have hr' : (⟨r.1, by omega⟩ : Fin R).castSucc = r := Fin.ext rfl
          simpa [hr'] using ht_lt_x ⟨r.1, by omega⟩
        have hlt2 : xCoord ⟨r.1 - 1, by omega⟩ < t r := by
          have hr'' : (⟨r.1 - 1, by omega⟩ : Fin R).succ = r := Fin.ext (by dsimp; omega)
          simpa [hr''] using hx_lt_t ⟨r.1 - 1, by omega⟩
        rw [← hs] at hlt1 hlt2
        have h1 : s.1 < r.1 := Fin.lt_def.mp (hxStrict.lt_iff_lt.mp hlt1)
        have h2 : r.1 - 1 < s.1 := Fin.lt_def.mp (hxStrict.lt_iff_lt.mp hlt2)
        omega
  have hline_inj : ∀ r : Fin (R + 1), Function.Injective (fun i : Fin m => lineVal a b i (t r)) := by
    intro r i j hij; by_contra hne
    exact ht_not_mem r (((lineVal_eq_iff a b ha hne (t r)).mp hij) ▸ interX_mem_fst_verts a b ha hne)
  choose σ hσ using fun r => exists_strictMono_perm (fun i => lineVal a b i (t r)) (hline_inj r)
  have hσ0 : ∀ k : Fin m, σ 0 k = Fin.rev k := by
    have hrev : StrictMono ((fun i => lineVal a b i (t 0)) ∘ Fin.revPerm) := by
      intro k₁ k₂ hk
      have hrev_lt : Fin.rev k₂ < Fin.rev k₁ := Fin.rev_lt_rev.mpr hk
      obtain ⟨s, hs⟩ := (hxMem (interX a b (Fin.rev k₂) (Fin.rev k₁))).mp
        (interX_mem_fst_verts a b ha hrev_lt.ne)
      exact lineVal_lt_of_lt_interX a b ha hrev_lt (hs ▸ ht0_lt_all s)
    have heq := perm_eq_of_strictMono (hσ 0) hrev
    intro k; simp [heq]
  have hσR : ∀ k : Fin m, σ (Fin.last R) k = k := by
    have hid : StrictMono ((fun i => lineVal a b i (t (Fin.last R))) ∘ (1 : Equiv.Perm (Fin m))) := by
      intro k₁ k₂ hk
      obtain ⟨s, hs⟩ := (hxMem (interX a b k₁ k₂)).mp (interX_mem_fst_verts a b ha hk.ne)
      exact lineVal_lt_of_interX_lt a b ha hk (hs ▸ hall_lt_tR s)
    have heq := perm_eq_of_strictMono (hσ (Fin.last R)) hid
    intro k; simp [heq]
  have hmono_left : ∀ r : Fin R, Monotone (fun k : Fin m => lineVal a b (σ r.castSucc k) (xCoord r)) := by
    intro r k₁ k₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · by_contra! hgt
      have htl : lineVal a b (σ r.castSucc k₁) (t r.castSucc) <
          lineVal a b (σ r.castSucc k₂) (t r.castSucc) := hσ r.castSucc hlt
      have hne : σ r.castSucc k₁ ≠ σ r.castSucc k₂ := (σ r.castSucc).injective.ne hlt.ne
      obtain ⟨s, hs⟩ := (hxMem (interX a b (σ r.castSucc k₁) (σ r.castSucc k₂))).mp
        (interX_mem_fst_verts a b ha hne)
      have hdiff1 := lineVal_diff a b ha hne (t r.castSucc)
      have hdiff2 := lineVal_diff a b ha hne (xCoord r)
      have htx := ht_lt_x r
      rcases lt_or_gt_of_ne hne with hij | hij
      · have hpos : 0 < a (σ r.castSucc k₂) - a (σ r.castSucc k₁) := sub_pos.mpr (ha hij)
        have h1 : interX a b (σ r.castSucc k₁) (σ r.castSucc k₂) < t r.castSucc := by nlinarith
        have h2 : xCoord r < interX a b (σ r.castSucc k₁) (σ r.castSucc k₂) := by nlinarith
        linarith
      · have hneg : a (σ r.castSucc k₂) - a (σ r.castSucc k₁) < 0 := sub_neg.mpr (ha hij)
        have h1 : t r.castSucc < interX a b (σ r.castSucc k₁) (σ r.castSucc k₂) := by nlinarith
        have h2 : interX a b (σ r.castSucc k₁) (σ r.castSucc k₂) < xCoord r := by nlinarith
        exact hno_left r s ⟨hs.symm ▸ h1, hs.symm ▸ h2⟩
  have hmono_right : ∀ r : Fin R, Monotone (fun k : Fin m => lineVal a b (σ r.succ k) (xCoord r)) := by
    intro r k₁ k₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · by_contra! hgt
      have htr : lineVal a b (σ r.succ k₁) (t r.succ) <
          lineVal a b (σ r.succ k₂) (t r.succ) := hσ r.succ hlt
      have hne : σ r.succ k₁ ≠ σ r.succ k₂ := (σ r.succ).injective.ne hlt.ne
      obtain ⟨s, hs⟩ := (hxMem (interX a b (σ r.succ k₁) (σ r.succ k₂))).mp
        (interX_mem_fst_verts a b ha hne)
      have hdiff1 := lineVal_diff a b ha hne (t r.succ)
      have hdiff2 := lineVal_diff a b ha hne (xCoord r)
      have hxt := hx_lt_t r
      rcases lt_or_gt_of_ne hne with hij | hij
      · have hpos : 0 < a (σ r.succ k₂) - a (σ r.succ k₁) := sub_pos.mpr (ha hij)
        have h1 : interX a b (σ r.succ k₁) (σ r.succ k₂) < t r.succ := by nlinarith
        have h2 : xCoord r < interX a b (σ r.succ k₁) (σ r.succ k₂) := by nlinarith
        exact hno_right r s ⟨hs.symm ▸ h2, hs.symm ▸ h1⟩
      · have hneg : a (σ r.succ k₂) - a (σ r.succ k₁) < 0 := sub_neg.mpr (ha hij)
        have h1 : t r.succ < interX a b (σ r.succ k₁) (σ r.succ k₂) := by nlinarith
        have h2 : interX a b (σ r.succ k₁) (σ r.succ k₂) < xCoord r := by nlinarith
        linarith
  have hyAt_eq : ∀ (r : Fin R) (k : Fin m),
      lineVal a b (σ r.succ k) (xCoord r) = lineVal a b (σ r.castSucc k) (xCoord r) := fun r k =>
    (monotone_comp_perm_eq (f := fun i => lineVal a b i (xCoord r)) (hmono_left r) (hmono_right r) k).symm
  refine ⟨R, xCoord, σ, hR, hxStrict, hxMem, hσ0, hσR, hmono_left, hyAt_eq, ?_, ?_⟩
  · intro r k₁ k₂ hlt hy
    have htl : lineVal a b (σ r.castSucc k₁) (t r.castSucc) <
        lineVal a b (σ r.castSucc k₂) (t r.castSucc) := hσ r.castSucc hlt
    have hne : σ r.castSucc k₁ ≠ σ r.castSucc k₂ := (σ r.castSucc).injective.ne hlt.ne
    have hxeq := (lineVal_eq_iff a b ha hne (xCoord r)).mp hy
    rcases lt_or_gt_of_ne hne with hij | hij
    · exfalso; linarith [lineVal_lt_of_lt_interX a b ha hij (hxeq ▸ ht_lt_x r)]
    · exact hij
  · intro r k₁ k₂ hlt hy
    have htr : lineVal a b (σ r.succ k₁) (t r.succ) <
        lineVal a b (σ r.succ k₂) (t r.succ) := hσ r.succ hlt
    have hne : σ r.succ k₁ ≠ σ r.succ k₂ := (σ r.succ).injective.ne hlt.ne
    have hy' : lineVal a b (σ r.succ k₁) (xCoord r) = lineVal a b (σ r.succ k₂) (xCoord r) := by
      rw [hyAt_eq, hyAt_eq, hy]
    rcases lt_or_gt_of_ne hne with hij | hij
    · exact hij
    · exfalso
      have hsym : xCoord r = interX a b (σ r.succ k₂) (σ r.succ k₁) :=
        (lineVal_eq_iff a b ha hij.ne (xCoord r)).mp hy'.symm
      linarith [lineVal_lt_of_interX_lt a b ha hij (hsym ▸ hx_lt_t r)]

/-- Helper: singleton block implies `σ r.succ k = σ r.castSucc k`. -/
private lemma singleton_perm_eq {m R : ℕ} (a b : Fin m → ℝ) (ha : StrictMono a)
    (xCoord : Fin R → ℝ) (σ : Fin (R + 1) → Equiv.Perm (Fin m))
    (hyAt_eq : ∀ (r : Fin R) (k : Fin m),
      lineVal a b (σ r.succ k) (xCoord r) = lineVal a b (σ r.castSucc k) (xCoord r))
    (r : Fin R) (k : Fin m)
    (hnotV : (xCoord r, lineVal a b (σ r.castSucc k) (xCoord r)) ∉ verts a b) :
    σ r.succ k = σ r.castSucc k := by
  by_contra hne
  apply hnotV
  rw [mem_verts_iff a b ha]
  have hsub : ({σ r.succ k, σ r.castSucc k} : Finset (Fin m)) ⊆
      Finset.univ.filter (fun l => lineVal a b l (xCoord r) = lineVal a b (σ r.castSucc k) (xCoord r)) := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hl with rfl | rfl
    · exact hyAt_eq r k
    · rfl
  exact (Finset.card_pair hne) ▸ Finset.card_le_card hsub

private def isIntGap {m R : ℕ} (a b : Fin m → ℝ) (xCoord : Fin R → ℝ)
    (σ : Fin (R + 1) → Equiv.Perm (Fin m)) (r : Fin R) (g : Fin (m + 1)) : Prop :=
  ∃ (hg1 : 0 < g.1) (hg2 : g.1 < m),
    lineVal a b (σ r.castSucc ⟨g.1 - 1, by omega⟩) (xCoord r) =
    lineVal a b (σ r.castSucc ⟨g.1, hg2⟩) (xCoord r)

private def isExtBotGap {m R : ℕ} (a b : Fin m → ℝ) (xCoord : Fin R → ℝ)
    (σ : Fin (R + 1) → Equiv.Perm (Fin m)) (r : Fin R) (g : Fin (m + 1)) : Prop :=
  ∃ (hg2 : g.1 < m), (xCoord r, lineVal a b (σ r.castSucc ⟨g.1, hg2⟩) (xCoord r)) ∈ verts a b ∧
    (∀ (hg1 : 0 < g.1),
      lineVal a b (σ r.castSucc ⟨g.1 - 1, by omega⟩) (xCoord r) <
      lineVal a b (σ r.castSucc ⟨g.1, hg2⟩) (xCoord r))

private def isExtTopGap {m R : ℕ} (a b : Fin m → ℝ) (xCoord : Fin R → ℝ)
    (σ : Fin (R + 1) → Equiv.Perm (Fin m)) (r : Fin R) (g : Fin (m + 1)) : Prop :=
  ∃ (hg1 : 0 < g.1), (xCoord r, lineVal a b (σ r.castSucc ⟨g.1 - 1, by omega⟩) (xCoord r)) ∈ verts a b ∧
    (∀ (hg2 : g.1 < m),
      lineVal a b (σ r.castSucc ⟨g.1 - 1, by omega⟩) (xCoord r) <
      lineVal a b (σ r.castSucc ⟨g.1, hg2⟩) (xCoord r))

private def isExtGap {m R : ℕ} (a b : Fin m → ℝ) (xCoord : Fin R → ℝ)
    (σ : Fin (R + 1) → Equiv.Perm (Fin m)) (r : Fin R) (g : Fin (m + 1)) : Prop :=
  isExtBotGap a b xCoord σ r g ∨ isExtTopGap a b xCoord σ r g

/-- Bound 1: Total external hits across all gaps `g : Fin (m + 1)` is at most `2 * (verts a b).card`. -/
private lemma sweep_ext_upper {m R : ℕ} (a b : Fin m → ℝ)
    (xCoord : Fin R → ℝ) (hxStrict : StrictMono xCoord)
    (σ : Fin (R + 1) → Equiv.Perm (Fin m))
    (hmono_left : ∀ r : Fin R, Monotone (fun k : Fin m => lineVal a b (σ r.castSucc k) (xCoord r))) :
    ∑ g : Fin (m + 1), (Finset.univ.filter (fun r : Fin R => isExtGap a b xCoord σ r g)).card ≤
    2 * (verts a b).card := by
  have hsum_prod : ∀ P : Fin R → Fin (m + 1) → Prop,
      ∑ g : Fin (m + 1), (Finset.univ.filter (fun r : Fin R => P r g)).card =
      ((Finset.univ : Finset (Fin R × Fin (m + 1))).filter (fun p => P p.1 p.2)).card := by
    intro P
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    exact (Fintype.sum_prod_type (fun p : Fin R × Fin (m + 1) => if P p.1 p.2 then 1 else 0)).symm
  have hbot : ∑ g : Fin (m + 1), (Finset.univ.filter (fun r : Fin R => isExtBotGap a b xCoord σ r g)).card ≤
      (verts a b).card := by
    rw [hsum_prod]
    let S := (Finset.univ : Finset (Fin R × Fin (m + 1))).filter (fun p => isExtBotGap a b xCoord σ p.1 p.2)
    let toV : Fin R × Fin (m + 1) → ℝ × ℝ := fun p =>
      if h : p.2.1 < m then (xCoord p.1, lineVal a b (σ p.1.castSucc ⟨p.2.1, h⟩) (xCoord p.1)) else (0, 0)
    have hmaps : ∀ p ∈ S, toV p ∈ verts a b := by
      intro p hp; obtain ⟨hg2, hv, _⟩ := (Finset.mem_filter.mp hp).2
      simp only [toV, dif_pos hg2]; exact hv
    have hinj : Set.InjOn toV (S : Set (Fin R × Fin (m + 1))) := by
      intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨hg1, _, hmin1⟩ := (Finset.mem_filter.mp hp₁).2
      obtain ⟨hg2, _, hmin2⟩ := (Finset.mem_filter.mp hp₂).2
      simp only [toV, dif_pos hg1, dif_pos hg2] at heq
      have hr : p₁.1 = p₂.1 := hxStrict.injective (congrArg Prod.fst heq)
      have hy : lineVal a b (σ p₁.1.castSucc ⟨p₁.2.1, hg1⟩) (xCoord p₁.1) =
          lineVal a b (σ p₁.1.castSucc ⟨p₂.2.1, hg2⟩) (xCoord p₁.1) := by
        have := congrArg Prod.snd heq; rwa [← hr] at this
      have hg : p₁.2 = p₂.2 := by
        by_contra hne
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · have hstep := hmin2 (by omega); rw [← hr] at hstep
          have hle := hmono_left p₁.1 (show (⟨p₁.2.1, hg1⟩ : Fin m) ≤ ⟨p₂.2.1 - 1, by omega⟩ by show p₁.2.1 ≤ p₂.2.1 - 1; omega)
          linarith
        · have hstep := hmin1 (by omega)
          have hle := hmono_left p₁.1 (show (⟨p₂.2.1, hg2⟩ : Fin m) ≤ ⟨p₁.2.1 - 1, by omega⟩ by show p₂.2.1 ≤ p₁.2.1 - 1; omega)
          linarith
      exact Prod.ext hr hg
    calc S.card = (S.image toV).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (verts a b).card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
  have htop : ∑ g : Fin (m + 1), (Finset.univ.filter (fun r : Fin R => isExtTopGap a b xCoord σ r g)).card ≤
      (verts a b).card := by
    rw [hsum_prod]
    let S := (Finset.univ : Finset (Fin R × Fin (m + 1))).filter (fun p => isExtTopGap a b xCoord σ p.1 p.2)
    let toV : Fin R × Fin (m + 1) → ℝ × ℝ := fun p =>
      if h : 0 < p.2.1 then (xCoord p.1, lineVal a b (σ p.1.castSucc ⟨p.2.1 - 1, by have := p.2.2; omega⟩) (xCoord p.1)) else (0, 0)
    have hmaps : ∀ p ∈ S, toV p ∈ verts a b := by
      intro p hp; obtain ⟨hg1, hv, _⟩ := (Finset.mem_filter.mp hp).2
      simp only [toV, dif_pos hg1]; exact hv
    have hinj : Set.InjOn toV (S : Set (Fin R × Fin (m + 1))) := by
      intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨hg1, _, hmax1⟩ := (Finset.mem_filter.mp hp₁).2
      obtain ⟨hg2, _, hmax2⟩ := (Finset.mem_filter.mp hp₂).2
      have h1lt := p₁.2.2; have h2lt := p₂.2.2
      simp only [toV, dif_pos hg1, dif_pos hg2] at heq
      have hr : p₁.1 = p₂.1 := hxStrict.injective (congrArg Prod.fst heq)
      have hy : lineVal a b (σ p₁.1.castSucc ⟨p₁.2.1 - 1, by omega⟩) (xCoord p₁.1) =
          lineVal a b (σ p₁.1.castSucc ⟨p₂.2.1 - 1, by omega⟩) (xCoord p₁.1) := by
        have := congrArg Prod.snd heq; rwa [← hr] at this
      have hg : p₁.2 = p₂.2 := by
        by_contra hne
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · have hstep := hmax1 (by omega)
          have hle := hmono_left p₁.1 (show (⟨p₁.2.1, by omega⟩ : Fin m) ≤ ⟨p₂.2.1 - 1, by omega⟩ by show p₁.2.1 ≤ p₂.2.1 - 1; omega)
          linarith
        · have hstep := hmax2 (by omega); rw [← hr] at hstep
          have hle := hmono_left p₁.1 (show (⟨p₂.2.1, by omega⟩ : Fin m) ≤ ⟨p₁.2.1 - 1, by omega⟩ by show p₂.2.1 ≤ p₁.2.1 - 1; omega)
          linarith
      exact Prod.ext hr hg
    calc S.card = (S.image toV).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (verts a b).card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
  have hunion : ∀ g : Fin (m + 1),
      (Finset.univ.filter (fun r : Fin R => isExtGap a b xCoord σ r g)).card ≤
      (Finset.univ.filter (fun r : Fin R => isExtBotGap a b xCoord σ r g)).card +
      (Finset.univ.filter (fun r : Fin R => isExtTopGap a b xCoord σ r g)).card := by
    intro g
    have hsub : Finset.univ.filter (fun r : Fin R => isExtGap a b xCoord σ r g) ⊆
        Finset.univ.filter (fun r : Fin R => isExtBotGap a b xCoord σ r g) ∪
        Finset.univ.filter (fun r : Fin R => isExtTopGap a b xCoord σ r g) := by
      intro r hr
      rcases (Finset.mem_filter.mp hr).2 with hb | ht
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  calc ∑ g : Fin (m + 1), (Finset.univ.filter (fun r : Fin R => isExtGap a b xCoord σ r g)).card
      ≤ ∑ g : Fin (m + 1), ((Finset.univ.filter (fun r : Fin R => isExtBotGap a b xCoord σ r g)).card +
          (Finset.univ.filter (fun r : Fin R => isExtTopGap a b xCoord σ r g)).card) :=
        Finset.sum_le_sum fun g _ => hunion g
    _ = (∑ g : Fin (m + 1), (Finset.univ.filter (fun r : Fin R => isExtBotGap a b xCoord σ r g)).card) +
        (∑ g : Fin (m + 1), (Finset.univ.filter (fun r : Fin R => isExtTopGap a b xCoord σ r g)).card) :=
        Finset.sum_add_distrib
    _ ≤ (verts a b).card + (verts a b).card := Nat.add_le_add hbot htop
    _ = 2 * (verts a b).card := by ring

/-- Bound 2: Total internal crossings across internal gaps equals `∑ v ∈ verts a b, (vdeg v - 1)`. -/
private lemma sweep_int_sum {m R : ℕ} (a b : Fin m → ℝ) (ha : StrictMono a)
    (xCoord : Fin R → ℝ) (hxStrict : StrictMono xCoord)
    (hxMem : ∀ x : ℝ, x ∈ (verts a b).image Prod.fst ↔ ∃ r : Fin R, xCoord r = x)
    (σ : Fin (R + 1) → Equiv.Perm (Fin m))
    (hmono_left : ∀ r : Fin R, Monotone (fun k : Fin m => lineVal a b (σ r.castSucc k) (xCoord r))) :
    ∑ g ∈ (Finset.univ : Finset (Fin (m + 1))).filter (fun g => 0 < g.1 ∧ g.1 < m),
      (Finset.univ.filter (fun r : Fin R => isIntGap a b xCoord σ r g)).card =
    ∑ v ∈ verts a b, (vdeg a b v - 1) := by
  let Mset := (Finset.univ : Finset (Fin (m + 1))).filter (fun g => 0 < g.1 ∧ g.1 < m)
  have hlhs : ∑ g ∈ Mset, (Finset.univ.filter (fun r : Fin R => isIntGap a b xCoord σ r g)).card =
      ∑ r : Fin R, (Mset.filter (fun g => isIntGap a b xCoord σ r g)).card := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
  rw [hlhs]
  have hVpart : ∑ v ∈ verts a b, (vdeg a b v - 1) =
      ∑ r : Fin R, ∑ v ∈ (verts a b).filter (fun v => v.1 = xCoord r), (vdeg a b v - 1) := by
    have h1 : ∑ v ∈ verts a b, (vdeg a b v - 1) =
        ∑ x ∈ (verts a b).image Prod.fst, ∑ v ∈ (verts a b).filter (fun v => v.1 = x), (vdeg a b v - 1) :=
      (Finset.sum_fiberwise_of_maps_to (fun v hv => Finset.mem_image.mpr ⟨v, hv, rfl⟩) _).symm
    rw [h1]
    refine (Finset.sum_bij (fun r _ => xCoord r) ?_ ?_ ?_ ?_).symm
    · intro r _; exact (hxMem (xCoord r)).mpr ⟨r, rfl⟩
    · intro r₁ _ r₂ _ h; exact hxStrict.injective h
    · intro x hx; obtain ⟨r, hr⟩ := (hxMem x).mp hx; exact ⟨r, Finset.mem_univ _, hr⟩
    · intro _ _; rfl
  rw [hVpart]
  refine Finset.sum_congr rfl fun r _ => ?_
  let yAt (k : Fin m) : ℝ := lineVal a b (σ r.castSucc k) (xCoord r)
  let Yvals : Finset ℝ := Finset.univ.image yAt
  have hfib_eq : ∀ y : ℝ,
      (Finset.univ.filter (fun k : Fin m => yAt k = y)).card = vdeg a b (xCoord r, y) := by
    intro y
    refine Finset.card_bij (fun k _ => σ r.castSucc k) ?_ ?_ ?_
    · intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
    · intro k₁ _ k₂ _ h; exact (σ r.castSucc).injective h
    · intro i hi
      exact ⟨(σ r.castSucc).symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [yAt] using (Finset.mem_filter.mp hi).2⟩, by simp⟩
  have hsplit_int : (Mset.filter (fun g => isIntGap a b xCoord σ r g)).card =
      ∑ y ∈ Yvals, (Mset.filter (fun g => ∃ hg1 : 0 < g.1, ∃ hg2 : g.1 < m,
        yAt ⟨g.1 - 1, by omega⟩ = y ∧ yAt ⟨g.1, hg2⟩ = y)).card := by
    have hmaps : Set.MapsTo (fun g : Fin (m + 1) => if h : g.1 < m then yAt ⟨g.1, h⟩ else 0)
        ((Mset.filter (fun g => isIntGap a b xCoord σ r g)) : Set (Fin (m + 1))) (Yvals : Set ℝ) := by
      intro g hg
      have hgm := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hg)).1).2.2
      simp only [dif_pos hgm]; exact Finset.mem_image.mpr ⟨⟨g.1, hgm⟩, Finset.mem_univ _, rfl⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun y _ => congrArg Finset.card ?_
    ext g
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hgM, ⟨hg1, hg2, heq⟩⟩, hy⟩
      simp only [dif_pos hg2] at hy
      exact ⟨hgM, hg1, hg2, heq.trans hy, hy⟩
    · rintro ⟨hgM, hg1, hg2, h1, h2⟩
      refine ⟨⟨hgM, hg1, hg2, h1.trans h2.symm⟩, ?_⟩
      simp only [dif_pos hg2]; exact h2
  have hfib_gaps : ∀ y ∈ Yvals,
      (Mset.filter (fun g => ∃ hg1 : 0 < g.1, ∃ hg2 : g.1 < m,
        yAt ⟨g.1 - 1, by omega⟩ = y ∧ yAt ⟨g.1, hg2⟩ = y)).card =
      (Finset.univ.filter (fun k : Fin m => yAt k = y)).card - 1 := by
    intro y hy
    let F := Finset.univ.filter (fun k : Fin m => yAt k = y)
    have hFne : F.Nonempty := by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    let lo := F.min' hFne
    have hlo_mem : lo ∈ F := Finset.min'_mem F hFne
    have hbij : (Mset.filter (fun g => ∃ hg1 : 0 < g.1, ∃ hg2 : g.1 < m,
          yAt ⟨g.1 - 1, by omega⟩ = y ∧ yAt ⟨g.1, hg2⟩ = y)).card = (F.erase lo).card := by
      refine Finset.card_bij (fun g hg => ⟨g.1, (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2.2⟩)
        ?_ ?_ ?_
      · intro g hg
        obtain ⟨hg1, hg2, h1, h2⟩ := (Finset.mem_filter.mp hg).2
        have hmemF : (⟨g.1, hg2⟩ : Fin m) ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
        have hprevF : (⟨g.1 - 1, by omega⟩ : Fin m) ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
        have hle : lo.1 ≤ g.1 - 1 := Finset.min'_le F _ hprevF
        refine Finset.mem_erase.mpr ⟨fun heq => ?_, hmemF⟩
        have : lo.1 = g.1 := congrArg (Fin.val : Fin m → ℕ) heq.symm
        omega
      · intro g₁ hg₁ g₂ hg₂ heq
        have hv : g₁.1 = g₂.1 := congrArg (Fin.val : Fin m → ℕ) heq
        exact Fin.ext hv
      · intro k hk
        obtain ⟨hkne, hkF⟩ := Finset.mem_erase.mp hk
        have hlo_lt : lo.1 < k.1 := Fin.lt_def.mp (lt_of_le_of_ne (Finset.min'_le F k hkF) hkne.symm)
        have hkpos : 0 < k.1 := by omega
        have hprev_y : yAt ⟨k.1 - 1, by omega⟩ = y := by
          have h1 : yAt lo ≤ yAt ⟨k.1 - 1, by omega⟩ := hmono_left r (by show lo.1 ≤ k.1 - 1; omega)
          have h2 : yAt ⟨k.1 - 1, by omega⟩ ≤ yAt k := hmono_left r (by show k.1 - 1 ≤ k.1; omega)
          have hlo_y : yAt lo = y := (Finset.mem_filter.mp hlo_mem).2
          have hk_y : yAt k = y := (Finset.mem_filter.mp hkF).2
          linarith
        refine ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkpos, k.2⟩,
            hkpos, k.2, hprev_y, (Finset.mem_filter.mp hkF).2⟩, Fin.ext rfl⟩
    rw [hbij, Finset.card_erase_of_mem hlo_mem]
  rw [hsplit_int]
  calc ∑ y ∈ Yvals, (Mset.filter (fun g => ∃ hg1 : 0 < g.1, ∃ hg2 : g.1 < m,
          yAt ⟨g.1 - 1, by omega⟩ = y ∧ yAt ⟨g.1, hg2⟩ = y)).card
      = ∑ y ∈ Yvals, (vdeg a b (xCoord r, y) - 1) :=
        Finset.sum_congr rfl fun y hy => by rw [hfib_gaps y hy, hfib_eq y]
    _ = ∑ y ∈ Yvals.filter (fun y => 2 ≤ vdeg a b (xCoord r, y)), (vdeg a b (xCoord r, y) - 1) := by
        rw [← Finset.sum_filter_add_sum_filter_not Yvals (fun y => 2 ≤ vdeg a b (xCoord r, y))]
        have h0 : ∑ y ∈ Yvals.filter (fun y => ¬ 2 ≤ vdeg a b (xCoord r, y)),
            (vdeg a b (xCoord r, y) - 1) = 0 :=
          Finset.sum_eq_zero fun y hy => by have := (Finset.mem_filter.mp hy).2; omega
        omega
    _ = ∑ v ∈ (verts a b).filter (fun v => v.1 = xCoord r), (vdeg a b v - 1) := by
        refine Finset.sum_bij (fun y _ => (xCoord r, y)) ?_ ?_ ?_ ?_
        · intro y hy; exact Finset.mem_filter.mpr ⟨(mem_verts_iff a b ha _).mpr (Finset.mem_filter.mp hy).2, rfl⟩
        · intro y₁ _ y₂ _ h; exact congrArg Prod.snd h
        · intro v hv
          obtain ⟨hvV, hvx⟩ := Finset.mem_filter.mp hv
          have hdeg2 : 2 ≤ vdeg a b v := (mem_verts_iff a b ha v).mp hvV
          have hpos : 0 < (Finset.univ.filter (fun i : Fin m => lineVal a b i v.1 = v.2)).card := by
            unfold vdeg at hdeg2; omega
          obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
          have hyY : v.2 ∈ Yvals := Finset.mem_image.mpr ⟨(σ r.castSucc).symm i, Finset.mem_univ _, by
            simpa [yAt, hvx] using (Finset.mem_filter.mp hi).2⟩
          refine ⟨v.2, Finset.mem_filter.mpr ⟨hyY, by rwa [← hvx]⟩, Prod.ext hvx.symm rfl⟩
        · intro _ _; rfl

/-- Helper: crossing step `r` where `g` is NOT internal preserves the lower-set `{σ k | k < g}`. -/
private lemma lower_set_inv {m R : ℕ} (a b : Fin m → ℝ)
    (xCoord : Fin R → ℝ) (σ : Fin (R + 1) → Equiv.Perm (Fin m))
    (hmono_left : ∀ r : Fin R, Monotone (fun k : Fin m => lineVal a b (σ r.castSucc k) (xCoord r)))
    (hyAt_eq : ∀ (r : Fin R) (k : Fin m),
      lineVal a b (σ r.succ k) (xCoord r) = lineVal a b (σ r.castSucc k) (xCoord r))
    (r : Fin R) (g : Fin (m + 1)) (hnotInt : ¬ isIntGap a b xCoord σ r g) :
    Finset.univ.image (fun k : Fin g.1 => σ r.succ ⟨k.1, by have := g.2; omega⟩) =
    Finset.univ.image (fun k : Fin g.1 => σ r.castSucc ⟨k.1, by have := g.2; omega⟩) := by
  have hgle : g.1 ≤ m := Nat.lt_succ_iff.mp g.2
  by_cases hg0 : g.1 = 0
  · ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨k, _⟩ <;> exact absurd k.2 (by omega)
  · by_cases hgm : g.1 = m
    · ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro _; exact ⟨⟨((σ r.castSucc).symm i).1, by have := ((σ r.castSucc).symm i).2; omega⟩, by simp⟩
      · intro _; exact ⟨⟨((σ r.succ).symm i).1, by have := ((σ r.succ).symm i).2; omega⟩, by simp⟩
    · have hg1 : 0 < g.1 := by omega
      have hg2 : g.1 < m := by omega
      have hsep : lineVal a b (σ r.castSucc ⟨g.1 - 1, by omega⟩) (xCoord r) <
          lineVal a b (σ r.castSucc ⟨g.1, hg2⟩) (xCoord r) :=
        lt_of_le_of_ne (hmono_left r (by show g.1 - 1 ≤ g.1; omega)) (fun h => hnotInt ⟨hg1, hg2, h⟩)
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have hiff_l : (∃ k : Fin g.1, σ r.castSucc ⟨k.1, by omega⟩ = i) ↔
          lineVal a b i (xCoord r) ≤ lineVal a b (σ r.castSucc ⟨g.1 - 1, by omega⟩) (xCoord r) := by
        constructor
        · rintro ⟨k, rfl⟩; exact hmono_left r (by show k.1 ≤ g.1 - 1; omega)
        · intro hle
          let j := (σ r.castSucc).symm i
          have hj : lineVal a b (σ r.castSucc j) (xCoord r) ≤
              lineVal a b (σ r.castSucc ⟨g.1 - 1, by omega⟩) (xCoord r) := by simpa [j] using hle
          have hjlt : j.1 < g.1 := by
            by_contra hge
            have hge' := hmono_left r (show (⟨g.1, hg2⟩ : Fin m) ≤ j by show g.1 ≤ j.1; omega)
            linarith
          exact ⟨⟨j.1, hjlt⟩, by simp [j]⟩
      have hiff_r : (∃ k : Fin g.1, σ r.succ ⟨k.1, by omega⟩ = i) ↔
          lineVal a b i (xCoord r) ≤ lineVal a b (σ r.castSucc ⟨g.1 - 1, by omega⟩) (xCoord r) := by
        constructor
        · rintro ⟨k, rfl⟩
          rw [hyAt_eq]; exact hmono_left r (by show k.1 ≤ g.1 - 1; omega)
        · intro hle
          let j := (σ r.succ).symm i
          have hj : lineVal a b (σ r.castSucc j) (xCoord r) ≤
              lineVal a b (σ r.castSucc ⟨g.1 - 1, by omega⟩) (xCoord r) := by
            rw [← hyAt_eq r j]; simpa [j] using hle
          have hjlt : j.1 < g.1 := by
            by_contra hge
            have hge' := hmono_left r (show (⟨g.1, hg2⟩ : Fin m) ≤ j by show g.1 ≤ j.1; omega)
            linarith
          exact ⟨⟨j.1, hjlt⟩, by simp [j]⟩
      exact hiff_r.trans hiff_l.symm

/-- Claim B: The outer envelopes `g = 0` and `g = m` together receive at least `3` external hits. -/
private lemma sweep_outer_ge_three {m R : ℕ} (hm : 3 ≤ m) (a b : Fin m → ℝ) (ha : StrictMono a)
    (hnc : ¬ ∃ p : ℝ × ℝ, ∀ i : Fin m, a i * p.1 + b i = p.2)
    (xCoord : Fin R → ℝ) (σ : Fin (R + 1) → Equiv.Perm (Fin m))
    (hσ0 : ∀ k : Fin m, σ 0 k = Fin.rev k)
    (hσR : ∀ k : Fin m, σ (Fin.last R) k = k)
    (hmono_left : ∀ r : Fin R, Monotone (fun k : Fin m => lineVal a b (σ r.castSucc k) (xCoord r)))
    (hyAt_eq : ∀ (r : Fin R) (k : Fin m),
      lineVal a b (σ r.succ k) (xCoord r) = lineVal a b (σ r.castSucc k) (xCoord r)) :
    3 ≤ (Finset.univ.filter (fun r : Fin R => isExtGap a b xCoord σ r 0)).card +
      (Finset.univ.filter (fun r : Fin R => isExtGap a b xCoord σ r (Fin.last m))).card := by
  let E0 := Finset.univ.filter (fun r : Fin R => isExtGap a b xCoord σ r 0)
  let Em := Finset.univ.filter (fun r : Fin R => isExtGap a b xCoord σ r (Fin.last m))
  have hE0_iff : ∀ r : Fin R, r ∈ E0 ↔ (xCoord r, lineVal a b (σ r.castSucc ⟨0, by omega⟩) (xCoord r)) ∈ verts a b := by
    intro r
    dsimp only [E0]
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, isExtGap, isExtBotGap, isExtTopGap]
    constructor
    · rintro (⟨_, hv, _⟩ | ⟨h0, _, _⟩)
      · exact hv
      · exact absurd h0 (by simp)
    · intro hv
      exact Or.inl ⟨by simp; omega, hv, fun h0 => absurd h0 (by simp)⟩
  have hEm_iff : ∀ r : Fin R, r ∈ Em ↔ (xCoord r, lineVal a b (σ r.castSucc ⟨m - 1, by omega⟩) (xCoord r)) ∈ verts a b := by
    intro r
    dsimp only [Em]
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, isExtGap, isExtBotGap, isExtTopGap]
    constructor
    · rintro (⟨hm', _, _⟩ | ⟨_, hv, _⟩)
      · simp at hm'
      · exact hv
    · intro hv
      exact Or.inr ⟨by simp; omega, hv, fun hm' => by simp at hm'⟩
  have hE0_step : ∀ r : Fin R, r ∉ E0 → σ r.succ ⟨0, by omega⟩ = σ r.castSucc ⟨0, by omega⟩ :=
    fun r hr => singleton_perm_eq a b ha xCoord σ hyAt_eq r ⟨0, by omega⟩ (fun hv => hr ((hE0_iff r).mpr hv))
  have hEm_step : ∀ r : Fin R, r ∉ Em → σ r.succ ⟨m - 1, by omega⟩ = σ r.castSucc ⟨m - 1, by omega⟩ :=
    fun r hr => singleton_perm_eq a b ha xCoord σ hyAt_eq r ⟨m - 1, by omega⟩ (fun hv => hr ((hEm_iff r).mpr hv))
  have hE0_pos : 1 ≤ E0.card := by
    by_contra h0
    have hemp : ∀ r : Fin R, r ∉ E0 := fun r hr => by have := Finset.card_pos.mpr ⟨r, hr⟩; omega
    have hconst : ∀ k : ℕ, (hk : k ≤ R) → σ ⟨k, by omega⟩ ⟨0, by omega⟩ = σ 0 ⟨0, by omega⟩ := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih => intro hk; exact (hE0_step ⟨k, by omega⟩ (hemp _)).trans (ih (by omega))
    have hbad := hconst R le_rfl
    have heq : (⟨0, by omega⟩ : Fin m) = Fin.rev ⟨0, by omega⟩ :=
      (hσR ⟨0, by omega⟩).symm.trans (hbad.trans (hσ0 ⟨0, by omega⟩))
    have hv := congrArg Fin.val heq; simp [Fin.rev] at hv; omega
  have hEm_pos : 1 ≤ Em.card := by
    by_contra h0
    have hemp : ∀ r : Fin R, r ∉ Em := fun r hr => by have := Finset.card_pos.mpr ⟨r, hr⟩; omega
    have hconst : ∀ k : ℕ, (hk : k ≤ R) → σ ⟨k, by omega⟩ ⟨m - 1, by omega⟩ = σ 0 ⟨m - 1, by omega⟩ := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih => intro hk; exact (hEm_step ⟨k, by omega⟩ (hemp _)).trans (ih (by omega))
    have hbad := hconst R le_rfl
    have heq : (⟨m - 1, by omega⟩ : Fin m) = Fin.rev ⟨m - 1, by omega⟩ :=
      (hσR ⟨m - 1, by omega⟩).symm.trans (hbad.trans (hσ0 ⟨m - 1, by omega⟩))
    have hv := congrArg Fin.val heq; simp [Fin.rev] at hv; omega
  by_contra hlt3
  change ¬ (3 ≤ E0.card + Em.card) at hlt3
  have hE0_one : E0.card = 1 := by omega
  have hEm_one : Em.card = 1 := by omega
  obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hE0_one
  obtain ⟨rₘ, hrₘ⟩ := Finset.card_eq_one.mp hEm_one
  have hr0lt : r₀.1 < R := r₀.2
  have hrmlt : rₘ.1 < R := rₘ.2
  have hpre0 : ∀ k : ℕ, (hk : k ≤ r₀.1) → σ ⟨k, by omega⟩ ⟨0, by omega⟩ = ⟨m - 1, by omega⟩ := by
    intro k; induction k with
    | zero =>
      intro _
      have hv := congrArg Fin.val (hσ0 ⟨0, by omega⟩); simp [Fin.rev] at hv
      ext; exact hv
    | succ k ih =>
      intro hk
      have hnot : (⟨k, by omega⟩ : Fin R) ∉ E0 := by
        rw [hr₀, Finset.mem_singleton]; intro h; have := congrArg Fin.val h; dsimp at this; omega
      exact (hE0_step ⟨k, by omega⟩ hnot).trans (ih (by omega))
  have hpost0 : ∀ d : ℕ, ∀ k : ℕ, (hk : k ≤ R) → R - k = d → r₀.1 < k →
      σ ⟨k, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    intro d; induction d with
    | zero =>
      intro k hk hd _
      have : (⟨k, by omega⟩ : Fin (R + 1)) = Fin.last R := Fin.ext (by simp; omega)
      rw [this, hσR]
    | succ d ih =>
      intro k hk hd hgt
      have hnot : (⟨k, by omega⟩ : Fin R) ∉ E0 := by
        rw [hr₀, Finset.mem_singleton]; intro h; have := congrArg Fin.val h; dsimp at this; omega
      exact (hE0_step ⟨k, by omega⟩ hnot).symm.trans (ih (k + 1) (by omega) (by omega) (by omega))
  have hprem : ∀ k : ℕ, (hk : k ≤ rₘ.1) → σ ⟨k, by omega⟩ ⟨m - 1, by omega⟩ = ⟨0, by omega⟩ := by
    intro k; induction k with
    | zero =>
      intro _
      have hv := congrArg Fin.val (hσ0 ⟨m - 1, by omega⟩); simp [Fin.rev] at hv
      ext; dsimp; omega
    | succ k ih =>
      intro hk
      have hnot : (⟨k, by omega⟩ : Fin R) ∉ Em := by
        rw [hrₘ, Finset.mem_singleton]; intro h; have := congrArg Fin.val h; dsimp at this; omega
      exact (hEm_step ⟨k, by omega⟩ hnot).trans (ih (by omega))
  have hpostm : ∀ d : ℕ, ∀ k : ℕ, (hk : k ≤ R) → R - k = d → rₘ.1 < k →
      σ ⟨k, by omega⟩ ⟨m - 1, by omega⟩ = ⟨m - 1, by omega⟩ := by
    intro d; induction d with
    | zero =>
      intro k hk hd _
      have : (⟨k, by omega⟩ : Fin (R + 1)) = Fin.last R := Fin.ext (by simp; omega)
      rw [this, hσR]
    | succ d ih =>
      intro k hk hd hgt
      have hnot : (⟨k, by omega⟩ : Fin R) ∉ Em := by
        rw [hrₘ, Finset.mem_singleton]; intro h; have := congrArg Fin.val h; dsimp at this; omega
      exact (hEm_step ⟨k, by omega⟩ hnot).symm.trans (ih (k + 1) (by omega) (by omega) (by omega))
  have h0_left : σ r₀.castSucc ⟨0, by omega⟩ = ⟨m - 1, by omega⟩ := hpre0 r₀.1 le_rfl
  have h0_right : σ r₀.succ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
    hpost0 (R - (r₀.1 + 1)) (r₀.1 + 1) (by omega) rfl (by omega)
  have hm_left : σ rₘ.castSucc ⟨m - 1, by omega⟩ = ⟨0, by omega⟩ := hprem rₘ.1 le_rfl
  have hm_right : σ rₘ.succ ⟨m - 1, by omega⟩ = ⟨m - 1, by omega⟩ :=
    hpostm (R - (rₘ.1 + 1)) (rₘ.1 + 1) (by omega) rfl (by omega)
  have h0_eq : lineVal a b ⟨m - 1, by omega⟩ (xCoord r₀) = lineVal a b ⟨0, by omega⟩ (xCoord r₀) := by
    calc lineVal a b ⟨m - 1, by omega⟩ (xCoord r₀)
        = lineVal a b (σ r₀.castSucc ⟨0, by omega⟩) (xCoord r₀) := by rw [h0_left]
      _ = lineVal a b (σ r₀.succ ⟨0, by omega⟩) (xCoord r₀) := (hyAt_eq r₀ ⟨0, by omega⟩).symm
      _ = lineVal a b ⟨0, by omega⟩ (xCoord r₀) := by rw [h0_right]
  have hm_eq : lineVal a b ⟨0, by omega⟩ (xCoord rₘ) = lineVal a b ⟨m - 1, by omega⟩ (xCoord rₘ) := by
    calc lineVal a b ⟨0, by omega⟩ (xCoord rₘ)
        = lineVal a b (σ rₘ.castSucc ⟨m - 1, by omega⟩) (xCoord rₘ) := by rw [hm_left]
      _ = lineVal a b (σ rₘ.succ ⟨m - 1, by omega⟩) (xCoord rₘ) := (hyAt_eq rₘ ⟨m - 1, by omega⟩).symm
      _ = lineVal a b ⟨m - 1, by omega⟩ (xCoord rₘ) := by rw [hm_right]
  have h0mne : (⟨0, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hx_eq : xCoord r₀ = xCoord rₘ :=
    ((lineVal_eq_iff a b ha h0mne (xCoord r₀)).mp h0_eq.symm).trans
      ((lineVal_eq_iff a b ha h0mne (xCoord rₘ)).mp hm_eq).symm
  let y₀ : ℝ := lineVal a b ⟨0, by omega⟩ (xCoord r₀)
  apply hnc
  refine ⟨(xCoord r₀, y₀), fun i => ?_⟩
  have hge : y₀ ≤ lineVal a b i (xCoord r₀) := by
    have h1 := hmono_left r₀ (show (⟨0, by omega⟩ : Fin m) ≤ (σ r₀.castSucc).symm i from Nat.zero_le _)
    dsimp only at h1
    rw [Equiv.apply_symm_apply, ← hyAt_eq r₀ ⟨0, by omega⟩, h0_right] at h1
    exact h1
  have hle : lineVal a b i (xCoord r₀) ≤ y₀ := by
    have h1 := hmono_left rₘ (show (σ rₘ.castSucc).symm i ≤ ⟨m - 1, by omega⟩ by
      have := ((σ rₘ.castSucc).symm i).2; show ((σ rₘ.castSucc).symm i).1 ≤ m - 1; omega)
    dsimp only at h1
    rw [Equiv.apply_symm_apply, hm_left, ← hx_eq] at h1
    exact h1
  exact le_antisymm hle hge

/-- Claim A: For every internal gap `0 < g < m`, either `g` gets an external hit strictly before
`rF`, or `m - g` gets an external hit strictly after `rL`. -/
private lemma sweep_pre_or_post {m R : ℕ} (a b : Fin m → ℝ) (ha : StrictMono a)
    (hnc : ¬ ∃ p : ℝ × ℝ, ∀ i : Fin m, a i * p.1 + b i = p.2)
    (xCoord : Fin R → ℝ) (σ : Fin (R + 1) → Equiv.Perm (Fin m))
    (hσ0 : ∀ k : Fin m, σ 0 k = Fin.rev k)
    (hσR : ∀ k : Fin m, σ (Fin.last R) k = k)
    (hmono_left : ∀ r : Fin R, Monotone (fun k : Fin m => lineVal a b (σ r.castSucc k) (xCoord r)))
    (hyAt_eq : ∀ (r : Fin R) (k : Fin m),
      lineVal a b (σ r.succ k) (xCoord r) = lineVal a b (σ r.castSucc k) (xCoord r))
    (g : Fin (m + 1)) (hg1 : 0 < g.1) (hg2 : g.1 < m)
    (rF : Fin R) (hrF_int : isIntGap a b xCoord σ rF g)
    (hrF_min : ∀ r : Fin R, r < rF → ¬ isIntGap a b xCoord σ r g)
    (rL : Fin R) (hrL_int : isIntGap a b xCoord σ rL ⟨m - g.1, by omega⟩)
    (hrL_max : ∀ r : Fin R, rL < r → ¬ isIntGap a b xCoord σ r ⟨m - g.1, by omega⟩) :
    (∃ r : Fin R, r < rF ∧ isExtGap a b xCoord σ r g) ∨
    (∃ r : Fin R, rL < r ∧ isExtGap a b xCoord σ r ⟨m - g.1, by omega⟩) := by
  let g' : Fin (m + 1) := ⟨m - g.1, by omega⟩
  have hg'1 : 0 < g'.1 := by dsimp [g']; omega
  have hg'2 : g'.1 < m := by dsimp [g']; omega
  have hrFlt : rF.1 < R := rF.2
  have hrLlt : rL.1 < R := rL.2
  by_contra hno
  have hnoPre : ∀ r : Fin R, r < rF → ¬ isExtGap a b xCoord σ r g :=
    fun r hr he => hno (Or.inl ⟨r, hr, he⟩)
  have hnoPost : ∀ r : Fin R, rL < r → ¬ isExtGap a b xCoord σ r g' :=
    fun r hr he => hno (Or.inr ⟨r, hr, he⟩)
  let ilo : Fin m := ⟨m - 1 - g.1, by omega⟩
  let ihi : Fin m := ⟨m - g.1, by omega⟩
  have hinv_pre : ∀ k : ℕ, (hk : k ≤ rF.1) →
      σ ⟨k, by omega⟩ ⟨g.1 - 1, by omega⟩ = ihi ∧
      σ ⟨k, by omega⟩ ⟨g.1, hg2⟩ = ilo ∧
      Finset.univ.image (fun j : Fin g.1 => σ ⟨k, by omega⟩ ⟨j.1, by omega⟩) =
      Finset.univ.filter (fun i : Fin m => ihi ≤ i) := by
    intro k; induction k with
    | zero =>
      intro _
      have hz : (⟨0, by omega⟩ : Fin (R + 1)) = 0 := rfl
      rw [hz]
      refine ⟨?_, ?_, ?_⟩
      · have hv := congrArg Fin.val (hσ0 ⟨g.1 - 1, by omega⟩); simp [Fin.rev] at hv; ext; dsimp [ihi]; omega
      · have hv := congrArg Fin.val (hσ0 ⟨g.1, hg2⟩); simp [Fin.rev] at hv; ext; dsimp [ilo]; omega
      · ext i
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨j, rfl⟩
          have hv := congrArg Fin.val (hσ0 ⟨j.1, by omega⟩); simp [Fin.rev] at hv
          show m - g.1 ≤ (σ 0 ⟨j.1, by omega⟩).1; omega
        · intro hi; have hi' : m - g.1 ≤ i.1 := hi
          refine ⟨⟨m - 1 - i.1, by omega⟩, ?_⟩
          have hv := congrArg Fin.val (hσ0 ⟨m - 1 - i.1, by omega⟩); simp [Fin.rev] at hv
          ext; dsimp at hv ⊢; omega
    | succ k ih =>
      intro hk
      obtain ⟨he1, he2, hset⟩ := ih (by omega)
      let r' : Fin R := ⟨k, by omega⟩
      have hr'lt : r' < rF := by show k < rF.1; omega
      have hnotExt := hnoPre r' hr'lt
      have hnotInt := hrF_min r' hr'lt
      have hlt : lineVal a b (σ r'.castSucc ⟨g.1 - 1, by omega⟩) (xCoord r') <
          lineVal a b (σ r'.castSucc ⟨g.1, hg2⟩) (xCoord r') :=
        lt_of_le_of_ne (hmono_left r' (by show g.1 - 1 ≤ g.1; omega)) (fun h => hnotInt ⟨hg1, hg2, h⟩)
      have hnotBot : (xCoord r', lineVal a b (σ r'.castSucc ⟨g.1, hg2⟩) (xCoord r')) ∉ verts a b :=
        fun hv => hnotExt (Or.inl ⟨hg2, hv, fun _ => hlt⟩)
      have hnotTop : (xCoord r', lineVal a b (σ r'.castSucc ⟨g.1 - 1, by omega⟩) (xCoord r')) ∉ verts a b :=
        fun hv => hnotExt (Or.inr ⟨hg1, hv, fun _ => hlt⟩)
      exact ⟨(singleton_perm_eq a b ha xCoord σ hyAt_eq r' ⟨g.1 - 1, by omega⟩ hnotTop).trans he1,
        (singleton_perm_eq a b ha xCoord σ hyAt_eq r' ⟨g.1, hg2⟩ hnotBot).trans he2,
        (lower_set_inv a b xCoord σ hmono_left hyAt_eq r' g hnotInt).trans hset⟩
  obtain ⟨hF1, hF2, hFset⟩ := hinv_pre rF.1 le_rfl
  have hF1' : σ rF.castSucc ⟨g.1 - 1, by omega⟩ = ihi := hF1
  have hF2' : σ rF.castSucc ⟨g.1, hg2⟩ = ilo := hF2
  have hFset' : Finset.univ.image (fun j : Fin g.1 => σ rF.castSucc ⟨j.1, by omega⟩) =
      Finset.univ.filter (fun i : Fin m => ihi ≤ i) := hFset
  obtain ⟨_, _, hFyEq⟩ := hrF_int
  have hFeq_val : lineVal a b ihi (xCoord rF) = lineVal a b ilo (xCoord rF) := by
    rw [← hF1', ← hF2']; exact hFyEq
  let y₀ : ℝ := lineVal a b ilo (xCoord rF)
  have hinv_post : ∀ d : ℕ, ∀ k : ℕ, (hk : k ≤ R) → R - k = d → rL.1 < k →
      σ ⟨k, by omega⟩ ⟨g'.1 - 1, by omega⟩ = ilo ∧
      σ ⟨k, by omega⟩ ⟨g'.1, hg'2⟩ = ihi ∧
      Finset.univ.image (fun j : Fin g'.1 => σ ⟨k, by omega⟩ ⟨j.1, by omega⟩) =
      Finset.univ.filter (fun i : Fin m => i ≤ ilo) := by
    intro d; induction d with
    | zero =>
      intro k hk hd _
      have heq : (⟨k, by omega⟩ : Fin (R + 1)) = Fin.last R := Fin.ext (by simp; omega)
      rw [heq]
      refine ⟨?_, ?_, ?_⟩
      · rw [hσR]; ext; dsimp [ilo, g']; omega
      · rw [hσR]
      · ext i
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, hσR]
        constructor
        · rintro ⟨j, rfl⟩; show j.1 ≤ m - 1 - g.1; have := j.2; dsimp [g'] at this; omega
        · intro hi; have hi' : i.1 ≤ m - 1 - g.1 := hi
          exact ⟨⟨i.1, by dsimp [g']; omega⟩, Fin.ext rfl⟩
    | succ d ih =>
      intro k hk hd hgt
      have hkR : k < R := by omega
      obtain ⟨he1, he2, hset⟩ := ih (k + 1) (by omega) (by omega) (by omega)
      let r' : Fin R := ⟨k, hkR⟩
      have hr'gt : rL < r' := by show rL.1 < k; omega
      have hnotExt := hnoPost r' hr'gt
      have hnotInt := hrL_max r' hr'gt
      have hlt : lineVal a b (σ r'.castSucc ⟨g'.1 - 1, by omega⟩) (xCoord r') <
          lineVal a b (σ r'.castSucc ⟨g'.1, hg'2⟩) (xCoord r') :=
        lt_of_le_of_ne (hmono_left r' (by show g'.1 - 1 ≤ g'.1; omega)) (fun h => hnotInt ⟨hg'1, hg'2, h⟩)
      have hnotBot : (xCoord r', lineVal a b (σ r'.castSucc ⟨g'.1, hg'2⟩) (xCoord r')) ∉ verts a b :=
        fun hv => hnotExt (Or.inl ⟨hg'2, hv, fun _ => hlt⟩)
      have hnotTop : (xCoord r', lineVal a b (σ r'.castSucc ⟨g'.1 - 1, by omega⟩) (xCoord r')) ∉ verts a b :=
        fun hv => hnotExt (Or.inr ⟨hg'1, hv, fun _ => hlt⟩)
      exact ⟨(singleton_perm_eq a b ha xCoord σ hyAt_eq r' ⟨g'.1 - 1, by omega⟩ hnotTop).symm.trans he1,
        (singleton_perm_eq a b ha xCoord σ hyAt_eq r' ⟨g'.1, hg'2⟩ hnotBot).symm.trans he2,
        (lower_set_inv a b xCoord σ hmono_left hyAt_eq r' g' hnotInt).symm.trans hset⟩
  obtain ⟨hL1, hL2, hLset⟩ := hinv_post (R - (rL.1 + 1)) (rL.1 + 1) (by omega) rfl (by omega)
  have hL1' : σ rL.succ ⟨g'.1 - 1, by omega⟩ = ilo := hL1
  have hL2' : σ rL.succ ⟨g'.1, hg'2⟩ = ihi := hL2
  have hLset' : Finset.univ.image (fun j : Fin g'.1 => σ rL.succ ⟨j.1, by omega⟩) =
      Finset.univ.filter (fun i : Fin m => i ≤ ilo) := hLset
  obtain ⟨_, _, hLyEq⟩ := hrL_int
  have hLeq_val : lineVal a b ilo (xCoord rL) = lineVal a b ihi (xCoord rL) := by
    rw [← hL1', ← hL2', hyAt_eq rL ⟨g'.1 - 1, by omega⟩, hyAt_eq rL ⟨g'.1, hg'2⟩, hLyEq]
  have hilone : ilo ≠ ihi := by intro h; have := congrArg Fin.val h; dsimp [ilo, ihi] at this; omega
  have hxEq : xCoord rL = xCoord rF :=
    ((lineVal_eq_iff a b ha hilone (xCoord rL)).mp hLeq_val).trans
      ((lineVal_eq_iff a b ha hilone (xCoord rF)).mp hFeq_val.symm).symm
  apply hnc
  refine ⟨(xCoord rF, y₀), fun i => ?_⟩
  by_cases hi : ihi ≤ i
  · have hiF : i ∈ Finset.univ.image (fun j : Fin g.1 => σ rF.castSucc ⟨j.1, by omega⟩) := by
      rw [hFset']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    obtain ⟨j, _, hjEq⟩ := Finset.mem_image.mp hiF
    have hle1 : lineVal a b i (xCoord rF) ≤ y₀ := by
      have h1 := hmono_left rF (show (⟨j.1, by omega⟩ : Fin m) ≤ ⟨g.1, hg2⟩ by show j.1 ≤ g.1; omega)
      dsimp only at h1; rw [hjEq, hF2'] at h1; exact h1
    have hge1 : y₀ ≤ lineVal a b i (xCoord rF) := by
      let k := (σ rL.succ).symm i
      have hkge : g'.1 ≤ k.1 := by
        by_contra! hklt
        have hmem : i ∈ Finset.univ.image (fun j : Fin g'.1 => σ rL.succ ⟨j.1, by omega⟩) :=
          Finset.mem_image.mpr ⟨⟨k.1, hklt⟩, Finset.mem_univ _, by simp [k]⟩
        rw [hLset'] at hmem
        have h1 : m - g.1 ≤ i.1 := hi
        have h2 : i.1 ≤ m - 1 - g.1 := (Finset.mem_filter.mp hmem).2
        omega
      have hmono := hmono_left rL (show (⟨g'.1, hg'2⟩ : Fin m) ≤ k by show g'.1 ≤ k.1; omega)
      dsimp only at hmono
      rw [← hyAt_eq rL ⟨g'.1, hg'2⟩, ← hyAt_eq rL k, hL2', hxEq, hFeq_val] at hmono
      simpa [y₀, k] using hmono
    exact le_antisymm hle1 hge1
  · have hle_ilo : i ≤ ilo := by
      have hnot : ¬ (m - g.1 ≤ i.1) := hi
      show i.1 ≤ m - 1 - g.1; omega
    have hge1 : y₀ ≤ lineVal a b i (xCoord rF) := by
      let k := (σ rF.castSucc).symm i
      have hkge : g.1 ≤ k.1 := by
        by_contra! hklt
        have hmem : i ∈ Finset.univ.image (fun j : Fin g.1 => σ rF.castSucc ⟨j.1, by omega⟩) :=
          Finset.mem_image.mpr ⟨⟨k.1, hklt⟩, Finset.mem_univ _, by simp [k]⟩
        rw [hFset'] at hmem
        exact hi (Finset.mem_filter.mp hmem).2
      have hmono := hmono_left rF (show (⟨g.1, hg2⟩ : Fin m) ≤ k by show g.1 ≤ k.1; omega)
      dsimp only at hmono
      rw [hF2'] at hmono
      simpa [y₀, k] using hmono
    have hiL : i ∈ Finset.univ.image (fun j : Fin g'.1 => σ rL.succ ⟨j.1, by omega⟩) := by
      rw [hLset']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_ilo⟩
    obtain ⟨j, _, hjEq⟩ := Finset.mem_image.mp hiL
    have hle1 : lineVal a b i (xCoord rF) ≤ y₀ := by
      have hmono := hmono_left rL (show (⟨j.1, by omega⟩ : Fin m) ≤ ⟨g'.1 - 1, by omega⟩ by show j.1 ≤ g'.1 - 1; omega)
      dsimp only at hmono
      rw [← hyAt_eq rL ⟨j.1, by omega⟩, ← hyAt_eq rL ⟨g'.1 - 1, by omega⟩, hjEq, hL1', hxEq] at hmono
      exact hmono
    exact le_antisymm hle1 hge1

/-- Main sweepline Melchior inequality: `3 + ∑ v ∈ verts a b, vdeg a b v ≤ 3 * (verts a b).card`. -/
theorem sweep_melchior {m : ℕ} (hm : 3 ≤ m) (a b : Fin m → ℝ) (ha : StrictMono a)
    (hnc : ¬ ∃ p : ℝ × ℝ, ∀ i : Fin m, a i * p.1 + b i = p.2) :
    3 + ∑ v ∈ verts a b, vdeg a b v ≤ 3 * (verts a b).card := by
  obtain ⟨R, xCoord, σ, _, hxStrict, hxMem, hσ0, hσR, hmono_left, hyAt_eq, hanti, hmono_r⟩ :=
    exists_sweep_data hm a b ha
  have hExt_upper := sweep_ext_upper a b xCoord hxStrict σ hmono_left
  have hInt_sum := sweep_int_sum a b ha xCoord hxStrict hxMem σ hmono_left
  have hOuter := sweep_outer_ge_three hm a b ha hnc xCoord σ hσ0 hσR hmono_left hyAt_eq
  -- Block endpoint bounds on crossing
  have hlast_le : ∀ (r : Fin R) (k : Fin m),
      (∀ j : Fin m, k < j → lineVal a b (σ r.castSucc k) (xCoord r) < lineVal a b (σ r.castSucc j) (xCoord r)) →
      σ r.castSucc k ≤ σ r.succ k := by
    intro r k hlast
    let j := (σ r.succ).symm (σ r.castSucc k)
    have hjy : lineVal a b (σ r.castSucc j) (xCoord r) = lineVal a b (σ r.castSucc k) (xCoord r) := by
      have := hyAt_eq r j; simpa [j] using this.symm
    have hjk : j ≤ k := by by_contra! hlt; linarith [hlast j hlt]
    rcases eq_or_lt_of_le hjk with heq | hlt
    · exact le_of_eq (by have h := congrArg (σ r.succ) heq; simpa [j] using h)
    · exact le_of_lt (by simpa [j] using hmono_r r hlt hjy)
  have hfirst_ge : ∀ (r : Fin R) (k : Fin m),
      (∀ j : Fin m, j < k → lineVal a b (σ r.castSucc j) (xCoord r) < lineVal a b (σ r.castSucc k) (xCoord r)) →
      σ r.succ k ≤ σ r.castSucc k := by
    intro r k hfirst
    let j := (σ r.succ).symm (σ r.castSucc k)
    have hjy : lineVal a b (σ r.castSucc j) (xCoord r) = lineVal a b (σ r.castSucc k) (xCoord r) := by
      have := hyAt_eq r j; simpa [j] using this.symm
    have hkj : k ≤ j := by by_contra! hlt; linarith [hfirst j hlt]
    rcases eq_or_lt_of_le hkj with heq | hlt
    · exact le_of_eq (by have h := congrArg (σ r.succ) heq; simpa [j] using h)
    · exact le_of_lt (by simpa [j] using hmono_r r hlt hjy.symm)
  let B (g : Fin (m + 1)) (hg1 : 0 < g.1) (hg2 : g.1 < m) (r : Fin (R + 1)) : Bool :=
    decide (σ r ⟨g.1 - 1, by omega⟩ < σ r ⟨g.1, hg2⟩)
  have hB_up : ∀ (g : Fin (m + 1)) (hg1 : 0 < g.1) (hg2 : g.1 < m) (r : Fin R),
      (B g hg1 hg2 r.castSucc = false ∧ B g hg1 hg2 r.succ = true) ↔ isIntGap a b xCoord σ r g := by
    intro g hg1 hg2 r
    dsimp only [B, isIntGap]
    constructor
    · rintro ⟨hf, ht⟩
      refine ⟨hg1, hg2, ?_⟩
      by_contra hne
      have hlt := lt_of_le_of_ne (hmono_left r (by show g.1 - 1 ≤ g.1; omega)) hne
      have hlast := hlast_le r ⟨g.1 - 1, by omega⟩ (fun j hj =>
        lt_of_lt_of_le hlt (hmono_left r (by have := Fin.lt_def.mp hj; dsimp at this; show g.1 ≤ j.1; omega)))
      have hfirst := hfirst_ge r ⟨g.1, hg2⟩ (fun j hj =>
        lt_of_le_of_lt (hmono_left r (by have := Fin.lt_def.mp hj; dsimp at this; show j.1 ≤ g.1 - 1; omega)) hlt)
      have h1 : ¬ (σ r.castSucc ⟨g.1 - 1, by omega⟩ < σ r.castSucc ⟨g.1, hg2⟩) := by
        simpa [decide_eq_false_iff_not] using hf
      have h2 : σ r.succ ⟨g.1 - 1, by omega⟩ < σ r.succ ⟨g.1, hg2⟩ := by
        simpa [decide_eq_true_iff] using ht
      exact h1 (lt_of_le_of_lt hlast (lt_of_lt_of_le h2 hfirst))
    · rintro ⟨_, _, heq⟩
      have hlt : (⟨g.1 - 1, by omega⟩ : Fin m) < ⟨g.1, hg2⟩ := by show g.1 - 1 < g.1; omega
      exact ⟨decide_eq_false (not_lt_of_gt (hanti r hlt heq)), decide_eq_true (hmono_r r hlt heq)⟩
  have hB_down_ext : ∀ (g : Fin (m + 1)) (hg1 : 0 < g.1) (hg2 : g.1 < m) (r : Fin R),
      B g hg1 hg2 r.castSucc = true → B g hg1 hg2 r.succ = false → isExtGap a b xCoord σ r g := by
    intro g hg1 hg2 r ht hf
    by_contra hnotExt
    have hnotInt : ¬ isIntGap a b xCoord σ r g := fun hint => by
      have := ((hB_up g hg1 hg2 r).mpr hint).1; rw [ht] at this; exact Bool.noConfusion this
    have hlt := lt_of_le_of_ne (hmono_left r (by show g.1 - 1 ≤ g.1; omega)) (fun h => hnotInt ⟨hg1, hg2, h⟩)
    have he1 := singleton_perm_eq a b ha xCoord σ hyAt_eq r ⟨g.1 - 1, by omega⟩
      (fun hv => hnotExt (Or.inr ⟨hg1, hv, fun _ => hlt⟩))
    have he2 := singleton_perm_eq a b ha xCoord σ hyAt_eq r ⟨g.1, hg2⟩
      (fun hv => hnotExt (Or.inl ⟨hg2, hv, fun _ => hlt⟩))
    dsimp only [B] at ht hf; rw [he1, he2, ht] at hf; exact Bool.noConfusion hf
  have hB0 : ∀ (g : Fin (m + 1)) (hg1 : 0 < g.1) (hg2 : g.1 < m), B g hg1 hg2 0 = false := by
    intro g hg1 hg2; dsimp only [B]; rw [hσ0, hσ0]
    exact decide_eq_false (not_lt_of_gt (Fin.rev_lt_rev.mpr (by show g.1 - 1 < g.1; omega)))
  have hBR : ∀ (g : Fin (m + 1)) (hg1 : 0 < g.1) (hg2 : g.1 < m), B g hg1 hg2 (Fin.last R) = true := by
    intro g hg1 hg2; dsimp only [B]; rw [hσR, hσR]
    exact decide_eq_true (by show g.1 - 1 < g.1; omega)
  have hint_ne : ∀ (g : Fin (m + 1)) (hg1 : 0 < g.1) (hg2 : g.1 < m),
      (Finset.univ.filter (fun r : Fin R => isIntGap a b xCoord σ r g)).Nonempty := by
    intro g hg1 hg2
    have hcnt := bool_sweep_count (B g hg1 hg2) (hB0 g hg1 hg2) (hBR g hg1 hg2)
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter (fun r : Fin R =>
      B g hg1 hg2 r.castSucc = false ∧ B g hg1 hg2 r.succ = true)).card by omega)
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hB_up g hg1 hg2 r).mp (Finset.mem_filter.mp hr).2⟩⟩
  let rFirst (g : Fin (m + 1)) (hg1 : 0 < g.1) (hg2 : g.1 < m) : Fin R :=
    (Finset.univ.filter (fun r : Fin R => isIntGap a b xCoord σ r g)).min' (hint_ne g hg1 hg2)
  let rLast (g : Fin (m + 1)) (hg1 : 0 < g.1) (hg2 : g.1 < m) : Fin R :=
    (Finset.univ.filter (fun r : Fin R => isIntGap a b xCoord σ r g)).max' (hint_ne g hg1 hg2)
  have hB_before : ∀ (g : Fin (m + 1)) (hg1 : 0 < g.1) (hg2 : g.1 < m) (k : ℕ) (hk : k ≤ (rFirst g hg1 hg2).1),
      B g hg1 hg2 ⟨k, by have := (rFirst g hg1 hg2).2; omega⟩ = false := by
    intro g hg1 hg2 k; induction k with
    | zero => intro _; exact hB0 g hg1 hg2
    | succ k ih =>
      intro hk; have hrFlt := (rFirst g hg1 hg2).2
      let r' : Fin R := ⟨k, by omega⟩
      have hprev : B g hg1 hg2 r'.castSucc = false := ih (by omega)
      by_contra htrue
      have hr_eq : r'.succ = ⟨k + 1, by omega⟩ := Fin.ext rfl
      rw [← hr_eq] at htrue
      have htr : B g hg1 hg2 r'.succ = true := by cases h : B g hg1 hg2 r'.succ <;> simp_all
      have hint := (hB_up g hg1 hg2 r').mp ⟨hprev, htr⟩
      have hmin : (rFirst g hg1 hg2).1 ≤ k :=
        Finset.min'_le (Finset.univ.filter (fun r : Fin R => isIntGap a b xCoord σ r g)) r'
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hint⟩)
      omega
  have hB_after : ∀ (g : Fin (m + 1)) (hg1 : 0 < g.1) (hg2 : g.1 < m) (d k : ℕ) (hk : k ≤ R),
      R - k = d → (rLast g hg1 hg2).1 < k → B g hg1 hg2 ⟨k, by omega⟩ = true := by
    intro g hg1 hg2 d; induction d with
    | zero =>
      intro k hk hd _
      have : (⟨k, by omega⟩ : Fin (R + 1)) = Fin.last R := Fin.ext (by simp; omega)
      rw [this]; exact hBR g hg1 hg2
    | succ d ih =>
      intro k hk hd hgt
      let r' : Fin R := ⟨k, by omega⟩
      have hnext : B g hg1 hg2 r'.succ = true := ih (k + 1) (by omega) (by omega) (by omega)
      by_contra hfalse
      have hr_eq : r'.castSucc = ⟨k, by omega⟩ := Fin.ext rfl
      rw [← hr_eq] at hfalse
      have hfl : B g hg1 hg2 r'.castSucc = false := by cases h : B g hg1 hg2 r'.castSucc <;> simp_all
      have hint := (hB_up g hg1 hg2 r').mp ⟨hfl, hnext⟩
      have hmax : k ≤ (rLast g hg1 hg2).1 :=
        Finset.le_max' (Finset.univ.filter (fun r : Fin R => isIntGap a b xCoord σ r g)) r'
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hint⟩)
      omega
  let Mset := (Finset.univ : Finset (Fin (m + 1))).filter (fun g => 0 < g.1 ∧ g.1 < m)
  have hMcard : Mset.card = m - 1 := by
    have hbij : Mset.card = (Finset.Ioo 0 m).card := by
      refine Finset.card_bij (fun g _ => g.1)
        (fun g hg => Finset.mem_Ioo.mpr (Finset.mem_filter.mp hg).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => let ⟨h1, h2⟩ := Finset.mem_Ioo.mp hk
          ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩)
    rw [hbij, Nat.card_Ioo]; omega
  let preInd (g : Fin (m + 1)) : ℕ :=
    if h : 0 < g.1 ∧ g.1 < m then
      if ∃ r : Fin R, r < rFirst g h.1 h.2 ∧ isExtGap a b xCoord σ r g then 1 else 0
    else 0
  let postInd (g : Fin (m + 1)) : ℕ :=
    if h : 0 < g.1 ∧ g.1 < m then
      if ∃ r : Fin R, rLast g h.1 h.2 < r ∧ isExtGap a b xCoord σ r g then 1 else 0
    else 0
  have hExt_per_g : ∀ g ∈ Mset,
      (Finset.univ.filter (fun r : Fin R => isIntGap a b xCoord σ r g)).card - 1 +
      preInd g + postInd g ≤
      (Finset.univ.filter (fun r : Fin R => isExtGap a b xCoord σ r g)).card := by
    intro g hg
    obtain ⟨hg1, hg2⟩ := (Finset.mem_filter.mp hg).2
    dsimp only [preInd, postInd]
    rw [dif_pos ⟨hg1, hg2⟩, dif_pos ⟨hg1, hg2⟩]
    let Down := Finset.univ.filter (fun r : Fin R =>
      B g hg1 hg2 r.castSucc = true ∧ B g hg1 hg2 r.succ = false)
    let Pre := Finset.univ.filter (fun r : Fin R => r < rFirst g hg1 hg2 ∧ isExtGap a b xCoord σ r g)
    let Post := Finset.univ.filter (fun r : Fin R => rLast g hg1 hg2 < r ∧ isExtGap a b xCoord σ r g)
    have hdisj1 : Disjoint Down Pre := Finset.disjoint_left.mpr fun r hrD hrP => by
      have ht := (Finset.mem_filter.mp hrD).2.1
      have hlt : r.1 < (rFirst g hg1 hg2).1 := Fin.lt_def.mp (Finset.mem_filter.mp hrP).2.1
      have hf := hB_before g hg1 hg2 r.1 (by omega)
      change B g hg1 hg2 r.castSucc = false at hf
      rw [ht] at hf; exact Bool.noConfusion hf
    have hdisj2 : Disjoint Down Post := Finset.disjoint_left.mpr fun r hrD hrPo => by
      have hf := (Finset.mem_filter.mp hrD).2.2
      have hgt : (rLast g hg1 hg2).1 < r.1 := Fin.lt_def.mp (Finset.mem_filter.mp hrPo).2.1
      have hrlt := r.2
      have ht := hB_after g hg1 hg2 (R - (r.1 + 1)) (r.1 + 1) (by omega) rfl (by omega)
      change B g hg1 hg2 r.succ = true at ht
      rw [hf] at ht; exact Bool.noConfusion ht
    have hdisj3 : Disjoint Pre Post := Finset.disjoint_left.mpr fun r hrP hrPo => by
      have hfl : rFirst g hg1 hg2 ≤ rLast g hg1 hg2 :=
        Finset.min'_le (Finset.univ.filter (fun r : Fin R => isIntGap a b xCoord σ r g)) _
          (Finset.max'_mem _ (hint_ne g hg1 hg2))
      exact not_lt_of_ge hfl ((Finset.mem_filter.mp hrPo).2.1.trans (Finset.mem_filter.mp hrP).2.1)
    have hu : Down ∪ Pre ∪ Post ⊆ Finset.univ.filter (fun r : Fin R => isExtGap a b xCoord σ r g) :=
      Finset.union_subset (Finset.union_subset
        (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hB_down_ext g hg1 hg2 r (Finset.mem_filter.mp hr).2.1 (Finset.mem_filter.mp hr).2.2⟩)
        (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.2⟩))
        (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.2⟩)
    have hcard_union : Down.card + Pre.card + Post.card ≤
        (Finset.univ.filter (fun r : Fin R => isExtGap a b xCoord σ r g)).card := by
      have hc := Finset.card_le_card hu
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj2, hdisj3⟩),
          Finset.card_union_of_disjoint hdisj1] at hc
      exact hc
    have hDown_eq : Down.card = (Finset.univ.filter (fun r : Fin R => isIntGap a b xCoord σ r g)).card - 1 := by
      have hcnt := bool_sweep_count (B g hg1 hg2) (hB0 g hg1 hg2) (hBR g hg1 hg2)
      have hUp_eq : (Finset.univ.filter (fun r : Fin R =>
          B g hg1 hg2 r.castSucc = false ∧ B g hg1 hg2 r.succ = true)).card =
          (Finset.univ.filter (fun r : Fin R => isIntGap a b xCoord σ r g)).card := by
        congr 1; ext r; simp [hB_up g hg1 hg2 r]
      rw [hUp_eq] at hcnt; dsimp only [Down]; omega
    have hPre_ind : (if ∃ r : Fin R, r < rFirst g hg1 hg2 ∧ isExtGap a b xCoord σ r g then 1 else 0) ≤ Pre.card := by
      split_ifs with h
      · obtain ⟨r, hr⟩ := h; exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
      · exact Nat.zero_le _
    have hPost_ind : (if ∃ r : Fin R, rLast g hg1 hg2 < r ∧ isExtGap a b xCoord σ r g then 1 else 0) ≤ Post.card := by
      split_ifs with h
      · obtain ⟨r, hr⟩ := h; exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
      · exact Nat.zero_le _
    omega
  have hpost_reindex : ∑ g ∈ Mset, postInd g = ∑ g ∈ Mset, postInd ⟨m - g.1, by omega⟩ := by
    refine Finset.sum_bij (fun g _ => ⟨m - g.1, by omega⟩) ?_ ?_ ?_
      (fun g hg => congrArg postInd (Fin.ext (by have := (Finset.mem_filter.mp hg).2; dsimp; omega)))
    · intro g hg; obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hg).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
    · intro g₁ hg₁ g₂ hg₂ heq
      have h1 := (Finset.mem_filter.mp hg₁).2.2; have h2 := (Finset.mem_filter.mp hg₂).2.2
      have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega)
    · intro g hg; obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hg).2
      exact ⟨⟨m - g.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩
  have hpre_post_ge : m - 1 ≤ (∑ g ∈ Mset, preInd g) + (∑ g ∈ Mset, postInd g) := by
    rw [hpost_reindex, ← Finset.sum_add_distrib]
    calc m - 1 = ∑ _g ∈ Mset, 1 := by simp [hMcard]
      _ ≤ ∑ g ∈ Mset, (preInd g + postInd ⟨m - g.1, by omega⟩) := by
        refine Finset.sum_le_sum fun g hg => ?_
        obtain ⟨hg1, hg2⟩ := (Finset.mem_filter.mp hg).2
        let g' : Fin (m + 1) := ⟨m - g.1, by omega⟩
        have hg'1 : 0 < g'.1 := by dsimp [g']; omega
        have hg'2 : g'.1 < m := by dsimp [g']; omega
        dsimp only [preInd, postInd]
        rw [dif_pos ⟨hg1, hg2⟩, dif_pos ⟨hg'1, hg'2⟩]
        have hor := sweep_pre_or_post a b ha hnc xCoord σ hσ0 hσR hmono_left hyAt_eq g hg1 hg2
          (rFirst g hg1 hg2)
          ((Finset.mem_filter.mp (Finset.min'_mem _ (hint_ne g hg1 hg2))).2)
          (fun r hr hint => not_lt_of_ge
            (Finset.min'_le (Finset.univ.filter (fun r : Fin R => isIntGap a b xCoord σ r g)) r
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hint⟩)) hr)
          (rLast g' hg'1 hg'2)
          ((Finset.mem_filter.mp (Finset.max'_mem _ (hint_ne g' hg'1 hg'2))).2)
          (fun r hr hint => not_lt_of_ge
            (Finset.le_max' (Finset.univ.filter (fun r : Fin R => isIntGap a b xCoord σ r g')) r
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hint⟩)) hr)
        rcases hor with h1 | h2
        · rw [if_pos h1]; omega
        · rw [if_pos h2]; omega
  have hInt_ge1 : ∀ g ∈ Mset, 1 ≤ (Finset.univ.filter (fun r : Fin R => isIntGap a b xCoord σ r g)).card :=
    fun g hg => Finset.card_pos.mpr (hint_ne g (Finset.mem_filter.mp hg).2.1 (Finset.mem_filter.mp hg).2.2)
  have hMsum_lower : (∑ g ∈ Mset, (Finset.univ.filter (fun r : Fin R => isIntGap a b xCoord σ r g)).card) - (m - 1) +
      (∑ g ∈ Mset, preInd g) + (∑ g ∈ Mset, postInd g) ≤
      ∑ g ∈ Mset, (Finset.univ.filter (fun r : Fin R => isExtGap a b xCoord σ r g)).card := by
    have hsub_sum : ∑ g ∈ Mset, ((Finset.univ.filter (fun r : Fin R => isIntGap a b xCoord σ r g)).card - 1) + (m - 1) =
        ∑ g ∈ Mset, (Finset.univ.filter (fun r : Fin R => isIntGap a b xCoord σ r g)).card := by
      have h1 : ∑ g ∈ Mset, ((Finset.univ.filter (fun r : Fin R => isIntGap a b xCoord σ r g)).card - 1 + 1) =
          ∑ g ∈ Mset, (Finset.univ.filter (fun r : Fin R => isIntGap a b xCoord σ r g)).card :=
        Finset.sum_congr rfl fun g hg => Nat.sub_add_cancel (hInt_ge1 g hg)
      rw [Finset.sum_add_distrib] at h1; simpa [hMcard] using h1
    have hsum := Finset.sum_le_sum hExt_per_g
    simp_rw [Finset.sum_add_distrib] at hsum
    omega
  have hExt_split :
      (Finset.univ.filter (fun r : Fin R => isExtGap a b xCoord σ r 0)).card +
      (Finset.univ.filter (fun r : Fin R => isExtGap a b xCoord σ r (Fin.last m))).card +
      ∑ g ∈ Mset, (Finset.univ.filter (fun r : Fin R => isExtGap a b xCoord σ r g)).card =
      ∑ g : Fin (m + 1), (Finset.univ.filter (fun r : Fin R => isExtGap a b xCoord σ r g)).card := by
    have h0m : (0 : Fin (m + 1)) ≠ Fin.last m := by intro h; have := congrArg Fin.val h; simp at this; omega
    have hpart : (Finset.univ : Finset (Fin (m + 1))) = insert 0 (insert (Fin.last m) Mset) := by
      ext g; have hglt := g.2
      simp only [Finset.mem_univ, Finset.mem_insert, Mset, Finset.mem_filter, true_and, true_iff]
      by_cases h0 : g.1 = 0
      · exact Or.inl (Fin.ext h0)
      · by_cases hm' : g.1 = m
        · exact Or.inr (Or.inl (Fin.ext hm'))
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    rw [hpart, Finset.sum_insert (by simp [Mset, h0m]), Finset.sum_insert (by simp [Mset])]; omega
  have hdeg_sum : (∑ v ∈ verts a b, (vdeg a b v - 1)) + (verts a b).card = ∑ v ∈ verts a b, vdeg a b v := by
    have h1 : ∑ v ∈ verts a b, (vdeg a b v - 1 + 1) = ∑ v ∈ verts a b, vdeg a b v :=
      Finset.sum_congr rfl fun v hv => by have := (mem_verts_iff a b ha v).mp hv; omega
    rw [Finset.sum_add_distrib] at h1; simpa using h1
  have hm1_le : m - 1 ≤ ∑ v ∈ verts a b, (vdeg a b v - 1) := by
    rw [← hInt_sum]
    calc m - 1 = ∑ _g ∈ Mset, 1 := by simp [hMcard]
      _ ≤ ∑ g ∈ Mset, (Finset.univ.filter (fun r : Fin R => isIntGap a b xCoord σ r g)).card :=
        Finset.sum_le_sum hInt_ge1
  rw [hInt_sum] at hMsum_lower
  omega

/-- Corollary of sweepline Melchior: `#(vdeg = 4) + 3 ≤ #(vdeg = 2)`. -/
theorem sweep_t4_le_t2 {m : ℕ} (hm : 3 ≤ m) (a b : Fin m → ℝ) (ha : StrictMono a)
    (hnc : ¬ ∃ p : ℝ × ℝ, ∀ i : Fin m, a i * p.1 + b i = p.2) :
    ((verts a b).filter (fun v => vdeg a b v = 4)).card + 3 ≤
    ((verts a b).filter (fun v => vdeg a b v = 2)).card := by
  have hmel := sweep_melchior hm a b ha hnc
  let V := verts a b
  let V2 := V.filter (fun v => vdeg a b v = 2)
  let V4 := V.filter (fun v => vdeg a b v = 4)
  let Vrest := V.filter (fun v => vdeg a b v ≠ 2 ∧ vdeg a b v ≠ 4)
  have hunion : V = V2 ∪ V4 ∪ Vrest := by
    ext v; simp only [V2, V4, Vrest, Finset.mem_union, Finset.mem_filter]; tauto
  have hd1 : Disjoint V2 V4 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hd2 : Disjoint (V2 ∪ V4) Vrest := Finset.disjoint_left.mpr fun v hv1 hv2 => by
    rcases Finset.mem_union.mp hv1 with h | h
    · exact (Finset.mem_filter.mp hv2).2.1 (Finset.mem_filter.mp h).2
    · exact (Finset.mem_filter.mp hv2).2.2 (Finset.mem_filter.mp h).2
  have hsum_deg : ∑ v ∈ V, vdeg a b v =
      (∑ v ∈ V2, vdeg a b v) + (∑ v ∈ V4, vdeg a b v) + (∑ v ∈ Vrest, vdeg a b v) := by
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hd2, Finset.sum_union hd1]
  have hcard_split : V.card = V2.card + V4.card + Vrest.card := by
    conv_lhs => rw [hunion]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have h2 : ∑ v ∈ V2, vdeg a b v = 2 * V2.card := by
    calc ∑ v ∈ V2, vdeg a b v = ∑ _v ∈ V2, 2 := Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
      _ = 2 * V2.card := by simp [mul_comm]
  have h4 : ∑ v ∈ V4, vdeg a b v = 4 * V4.card := by
    calc ∑ v ∈ V4, vdeg a b v = ∑ _v ∈ V4, 4 := Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
      _ = 4 * V4.card := by simp [mul_comm]
  have hrest : 3 * Vrest.card ≤ ∑ v ∈ Vrest, vdeg a b v := by
    calc 3 * Vrest.card = ∑ _v ∈ Vrest, 3 := by simp [mul_comm]
      _ ≤ ∑ v ∈ Vrest, vdeg a b v := Finset.sum_le_sum fun v hv => by
        obtain ⟨hvV, hne2, hne4⟩ := Finset.mem_filter.mp hv
        have hge2 := (mem_verts_iff a b ha v).mp hvV; omega
  change V4.card + 3 ≤ V2.card
  change 3 + ∑ v ∈ V, vdeg a b v ≤ 3 * V.card at hmel
  omega

/-- Parabolic duality bridge: for any finite planar set `T` with `5 ≤ T.card` and
`NonCollinearFor 5 T`, `(linesWithPointsFor 4 T).ncard ≤ (linesWithPointsFor 2 T).ncard`. -/
theorem t4_le_t2_of_nonCollinear5 (T : Finset ℝ²) (hT5 : 5 ≤ T.card)
    (hcap : NonCollinearFor 5 (T : Set ℝ²)) :
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (T : Set ℝ²)).ncard := by
  let badC : Finset ℝ := (T ×ˢ T).image (fun pq =>
    if pq.1 1 = pq.2 1 then 0 else -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1))
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset badC
  let u : ℝ² → ℝ := fun p => p 0 + c * p 1
  have hu_inj : Set.InjOn u (T : Set ℝ²) := by
    intro p hp q hq heq
    by_contra hne
    by_cases hy : p 1 = q 1
    · have hx : p 0 = q 0 := by dsimp [u] at heq; rw [hy] at heq; linarith
      apply hne; ext i; fin_cases i <;> assumption
    · apply hc
      refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
      rw [if_neg hy]
      have hsub : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr hy
      dsimp only [u] at heq
      rw [div_eq_iff hsub]
      linarith
  let Uset : Finset ℝ := T.image u
  let m : ℕ := T.card
  have hUcard : Uset.card = m := Finset.card_image_of_injOn hu_inj
  let uIso : Fin m ≃o Uset := Uset.orderIsoOfFin hUcard
  choose pt hptT hptu using fun i : Fin m => Finset.mem_image.mp (uIso i).2
  have hpt_inj : Function.Injective pt := fun i j hij =>
    uIso.injective (Subtype.ext ((hptu i).symm.trans ((congrArg u hij).trans (hptu j))))
  have hpt_surj : ∀ p ∈ T, ∃ i : Fin m, pt i = p := by
    intro p hp
    let i := uIso.symm ⟨u p, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
    exact ⟨i, hu_inj (hptT i) hp (by simp [hptu i, i])⟩
  let a : Fin m → ℝ := fun i => u (pt i)
  let b : Fin m → ℝ := fun i => -(pt i 1)
  have ha : StrictMono a := fun i j h => by
    change u (pt i) < u (pt j); rw [hptu i, hptu j]; exact uIso.strictMono h
  have hnc : ¬ ∃ q : ℝ × ℝ, ∀ i : Fin m, a i * q.1 + b i = q.2 := by
    rintro ⟨⟨α, β⟩, hq⟩
    obtain ⟨U, hUT, hU5⟩ := Finset.exists_subset_card_eq hT5
    apply hcap (U : Set ℝ²) (Finset.coe_subset.mpr hUT) U.finite_toSet (by simpa using hU5)
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨!₂[c * β, -β], !₂[1 - c * α, α], fun p hp => ?_⟩
    obtain ⟨i, rfl⟩ := hpt_surj p (hUT hp)
    have hqi : (pt i 0 + c * pt i 1) * α - pt i 1 = β := by
      have h := hq i; dsimp only [a, b, u] at h; linarith
    refine ⟨pt i 0 + c * pt i 1, ?_⟩
    ext j
    fin_cases j
    · simp [vadd_eq_add]
      linear_combination c * hqi
    · simp [vadd_eq_add]
      linear_combination -hqi
  have hline_dual : ∀ (p q : ℝ²), p ∈ T → q ∈ T → p ≠ q →
      ∃ v : ℝ × ℝ, ∀ r : ℝ², r ∈ line[ℝ, p, q] ↔ u r * v.1 - r 1 = v.2 := by
    intro p q hp hq hpq
    have hune : u q - u p ≠ 0 := sub_ne_zero.mpr (fun h => hpq (hu_inj hq hp h).symm)
    let α : ℝ := (q 1 - p 1) / (u q - u p)
    let β : ℝ := u p * α - p 1
    refine ⟨(α, β), fun r => ?_⟩
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t, ht⟩
      have h0 : t * (q 0 - p 0) + p 0 = r 0 := by
        have := congrArg (fun x : ℝ² => x 0) ht
        simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using this
      have h1 : t * (q 1 - p 1) + p 1 = r 1 := by
        have := congrArg (fun x : ℝ² => x 1) ht
        simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using this
      have hu_r : u r = t * (u q - u p) + u p := by
        dsimp only [u]; rw [← h0, ← h1]; ring
      dsimp only [α, β]
      rw [hu_r, ← h1]
      field_simp [hune]
      ring
    · intro heq
      have hrel : (u r - u p) * (q 1 - p 1) = (r 1 - p 1) * (u q - u p) := by
        dsimp only [α, β] at heq
        have h1 : (u r - u p) * ((q 1 - p 1) / (u q - u p)) = r 1 - p 1 := by linarith
        have h2 := congrArg (fun x => x * (u q - u p)) h1
        field_simp [hune] at h2
        linarith
      refine ⟨(u r - u p) / (u q - u p), ?_⟩
      ext j
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
          PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        have h0rel : (u r - u p) * (q 0 - p 0) = (r 0 - p 0) * (u q - u p) := by
          dsimp only [u] at hrel ⊢; linear_combination -c * hrel
        rw [div_mul_eq_mul_div, h0rel, mul_div_cancel_right₀ _ hune]; ring
      · simp only [Fin.mk_one, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
          PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        rw [div_mul_eq_mul_div, hrel, mul_div_cancel_right₀ _ hune]; ring
  have hncard_eq : ∀ k : ℕ, 2 ≤ k →
      (linesWithPointsFor k (T : Set ℝ²)).ncard =
      ((verts a b).filter (fun v => vdeg a b v = k)).card := by
    intro k hk
    let V := verts a b
    let Vk := V.filter (fun v => vdeg a b v = k)
    let toLine : ℝ × ℝ → AffineSubspace ℝ ℝ² := fun v =>
      if h : 2 ≤ vdeg a b v then
        let F := Finset.univ.filter (fun i : Fin m => lineVal a b i v.1 = v.2)
        have h1lt : 1 < F.card := by change 1 < vdeg a b v; omega
        let ex := Finset.one_lt_card.mp h1lt
        line[ℝ, pt ex.choose, pt ex.choose_spec.2.choose]
      else ⊥
    have htoLine_spec : ∀ v : ℝ × ℝ, (hv : 2 ≤ vdeg a b v) →
        ∃ i j : Fin m, i ≠ j ∧ toLine v = line[ℝ, pt i, pt j] ∧
          lineVal a b i v.1 = v.2 ∧ lineVal a b j v.1 = v.2 := by
      intro v hv
      let F := Finset.univ.filter (fun i : Fin m => lineVal a b i v.1 = v.2)
      have h1lt : 1 < F.card := by change 1 < vdeg a b v; omega
      let ex := Finset.one_lt_card.mp h1lt
      let i := ex.choose; have hi := ex.choose_spec
      let j := hi.2.choose; have hj := hi.2.choose_spec
      refine ⟨i, j, hj.2, ?_, (Finset.mem_filter.mp hi.1).2, (Finset.mem_filter.mp hj.1).2⟩
      dsimp only [toLine]; rw [dif_pos hv]
    have htoLine_mem : ∀ v : ℝ × ℝ, (hv : 2 ≤ vdeg a b v) → ∀ r : ℝ²,
        r ∈ toLine v ↔ u r * v.1 - r 1 = v.2 := by
      intro v hv r
      obtain ⟨i, j, hij, hL, hi, hj⟩ := htoLine_spec v hv
      rw [hL]
      obtain ⟨v', hv'⟩ := hline_dual (pt i) (pt j) (hptT i) (hptT j) (hpt_inj.ne hij)
      have hv1 : u (pt i) * v'.1 - pt i 1 = v'.2 := (hv' (pt i)).mp (left_mem_affineSpan_pair ..)
      have hv2 : u (pt j) * v'.1 - pt j 1 = v'.2 := (hv' (pt j)).mp (right_mem_affineSpan_pair ..)
      have h1 : u (pt i) * v.1 - pt i 1 = v.2 := by simpa [lineVal, a, b, sub_eq_add_neg] using hi
      have h2 : u (pt j) * v.1 - pt j 1 = v.2 := by simpa [lineVal, a, b, sub_eq_add_neg] using hj
      have hune : u (pt i) - u (pt j) ≠ 0 := sub_ne_zero.mpr (ha.injective.ne hij)
      have hα : v'.1 = v.1 := by
        have hmul : (u (pt i) - u (pt j)) * (v'.1 - v.1) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h | h
        · exact absurd h hune
        · linarith
      have hβ : v'.2 = v.2 := by rw [hα] at hv1; linarith
      rw [hv', hα, hβ]
    have himg : (Vk.image toLine : Set (AffineSubspace ℝ ℝ²)) = linesWithPointsFor k (T : Set ℝ²) := by
      ext L
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Vk, Finset.mem_filter]
      constructor
      · rintro ⟨v, ⟨hvV, hvk⟩, rfl⟩
        have hv2 : 2 ≤ vdeg a b v := (mem_verts_iff a b ha v).mp hvV
        obtain ⟨i, j, hij, hL, _, _⟩ := htoLine_spec v hv2
        refine ⟨⟨pt i, hptT i, pt j, hptT j, hpt_inj.ne hij, hL.symm⟩, ?_⟩
        have hinter : ((toLine v : Set ℝ²) ∩ (T : Set ℝ²)) =
            ((Finset.univ.filter (fun l : Fin m => lineVal a b l v.1 = v.2)).image pt : Set ℝ²) := by
          ext r
          simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.coe_image,
            Set.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hrL, hrT⟩
            obtain ⟨l, rfl⟩ := hpt_surj r hrT
            exact ⟨l, by simpa [lineVal, a, b, sub_eq_add_neg] using (htoLine_mem v hv2 (pt l)).mp hrL, rfl⟩
          · rintro ⟨l, hl, rfl⟩
            exact ⟨(htoLine_mem v hv2 (pt l)).mpr (by simpa [lineVal, a, b, sub_eq_add_neg] using hl), hptT l⟩
        rw [hinter, Set.ncard_coe_finset, Finset.card_image_of_injective _ hpt_inj]
        exact hvk
      · rintro ⟨⟨p, hp, q, hq, hpq, rfl⟩, hcard⟩
        obtain ⟨v, hv⟩ := hline_dual p q hp hq hpq
        have hfib : ((line[ℝ, p, q] : Set ℝ²) ∩ (T : Set ℝ²)) =
            ((Finset.univ.filter (fun l : Fin m => lineVal a b l v.1 = v.2)).image pt : Set ℝ²) := by
          ext r
          simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.coe_image,
            Set.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hrL, hrT⟩
            obtain ⟨l, rfl⟩ := hpt_surj r hrT
            exact ⟨l, by simpa [lineVal, a, b, sub_eq_add_neg] using (hv (pt l)).mp hrL, rfl⟩
          · rintro ⟨l, hl, rfl⟩
            exact ⟨(hv (pt l)).mpr (by simpa [lineVal, a, b, sub_eq_add_neg] using hl), hptT l⟩
        have hvk : vdeg a b v = k := by
          rw [hfib, Set.ncard_coe_finset, Finset.card_image_of_injective _ hpt_inj] at hcard; exact hcard
        have hv2 : 2 ≤ vdeg a b v := by omega
        refine ⟨v, ⟨(mem_verts_iff a b ha v).mpr hv2, hvk⟩, ?_⟩
        obtain ⟨i, j, hij, hL, hi, hj⟩ := htoLine_spec v hv2
        rw [hL]
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne
          ((hv (pt i)).mpr (by simpa [lineVal, a, b, sub_eq_add_neg] using hi))
          ((hv (pt j)).mpr (by simpa [lineVal, a, b, sub_eq_add_neg] using hj))
          (hpt_inj.ne hij)
    have hinj : Set.InjOn toLine (Vk : Set (ℝ × ℝ)) := by
      intro v₁ hv₁ v₂ hv₂ heq
      have h1_2 : 2 ≤ vdeg a b v₁ := (mem_verts_iff a b ha v₁).mp (Finset.mem_filter.mp hv₁).1
      have h2_2 : 2 ≤ vdeg a b v₂ := (mem_verts_iff a b ha v₂).mp (Finset.mem_filter.mp hv₂).1
      obtain ⟨i, j, hij, hL1, hi1, hj1⟩ := htoLine_spec v₁ h1_2
      have hi2 := (htoLine_mem v₂ h2_2 (pt i)).mp (heq ▸ hL1 ▸ left_mem_affineSpan_pair ..)
      have hj2 := (htoLine_mem v₂ h2_2 (pt j)).mp (heq ▸ hL1 ▸ right_mem_affineSpan_pair ..)
      have hi1' : u (pt i) * v₁.1 - pt i 1 = v₁.2 := by simpa [lineVal, a, b, sub_eq_add_neg] using hi1
      have hj1' : u (pt j) * v₁.1 - pt j 1 = v₁.2 := by simpa [lineVal, a, b, sub_eq_add_neg] using hj1
      have hune : u (pt i) - u (pt j) ≠ 0 := sub_ne_zero.mpr (ha.injective.ne hij)
      have hα : v₁.1 = v₂.1 := by
        have hmul : (u (pt i) - u (pt j)) * (v₁.1 - v₂.1) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h | h
        · exact absurd h hune
        · linarith
      have hβ : v₁.2 = v₂.2 := by rw [hα] at hi1'; linarith
      exact Prod.ext hα hβ
    rw [← himg, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]
  rw [hncard_eq 4 (by decide), hncard_eq 2 (by decide)]
  have hm3 : 3 ≤ m := by dsimp [m]; omega
  have hmel := sweep_t4_le_t2 hm3 a b ha hnc
  omega

end Erdos101MelchiorSweep

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3.H1 := by
  intro s K hs
  refine ⟨max 5 (s * K + 1), fun T hN hcap hord => ?_⟩
  have hT5 : 5 ≤ T.card := (le_max_left _ _).trans hN
  have hTsK : s * K + 1 ≤ T.card := (le_max_right _ _).trans hN
  have ht4_le : (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (T : Set ℝ²)).ncard :=
    Erdos101MelchiorSweep.t4_le_t2_of_nonCollinear5 T hT5 hcap
  have hmul : s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ s * (K * T.card) :=
    Nat.mul_le_mul_left s (ht4_le.trans hord)
  have hTpos : 0 < T.card := by omega
  calc s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard
      ≤ s * (K * T.card) := hmul
    _ = (s * K) * T.card := by ring
    _ < T.card * T.card := Nat.mul_lt_mul_of_pos_right (by omega) hTpos
    _ = T.card ^ 2 := by ring
