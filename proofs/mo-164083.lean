import OMAStatements.S_mo_164083
import Mathlib

open OMA.S_mo_164083

theorem OMA.le_upper {n : ℕ} (F : Rows n) (i j t : Fin (n + 1)) (h : i ≤ j) :
    F j t ≤ upper F i t :=
  Finset.le_sup' (fun j => F j t) (Finset.mem_Ici.mpr h)

theorem OMA.upper_le {n : ℕ} (F : Rows n) (i t : Fin (n + 1)) (c : ℝ)
    (h : ∀ j, i ≤ j → F j t ≤ c) : upper F i t ≤ c :=
  Finset.sup'_le _ _ (fun j hj => h j (Finset.mem_Ici.mp hj))

theorem OMA.lower_le {n : ℕ} (F : Rows n) (i j t : Fin (n + 1)) (h : j ≤ i) :
    lower F i t ≤ F j t :=
  Finset.inf'_le (fun j => F j t) (Finset.mem_Iic.mpr h)

theorem OMA.le_lower {n : ℕ} (F : Rows n) (i t : Fin (n + 1)) (c : ℝ)
    (h : ∀ j, j ≤ i → c ≤ F j t) : c ≤ lower F i t :=
  Finset.le_inf' _ _ (fun j hj => h j (Finset.mem_Iic.mp hj))

theorem OMA.fwd {n : ℕ} (F : Rows n) (ε : ℝ)
    (h : ∀ i j t, i ≤ j → F j t - F i t ≤ 2 * ε) : Within F (project F) ε := by
  intro i t
  have h1 := OMA.le_upper F i i t le_rfl
  have h2 := OMA.lower_le F i i t le_rfl
  have h3 : upper F i t ≤ F i t + 2 * ε :=
    OMA.upper_le F i t _ (fun j hj => by linarith [h i j t hj])
  have h4 : F i t - 2 * ε ≤ lower F i t :=
    OMA.le_lower F i t _ (fun j hj => by linarith [h j i t hj])
  unfold project
  rw [abs_le]
  constructor <;> linarith

theorem OMA.anti {n : ℕ} (F : Rows n) : StochMonotone (project F) := by
  intro t i i' hii'
  have hu : upper F i' t ≤ upper F i t :=
    OMA.upper_le F i' t _ (fun j hj => OMA.le_upper F i j t (le_trans hii' hj))
  have hl : lower F i' t ≤ lower F i t :=
    OMA.le_lower F i t _ (fun j hj => OMA.lower_le F i' j t (le_trans hj hii'))
  show (upper F i' t + lower F i' t) / 2 ≤ (upper F i t + lower F i t) / 2
  linarith

theorem OMA.back {n : ℕ} (F G : Rows n) (ε : ℝ) (hG : StochMonotone G)
    (h : Within F G ε) : ∀ i j t, i ≤ j → F j t - F i t ≤ 2 * ε := by
  intro i j t hij
  have a := hG t hij
  have b := (abs_le.mp (h i t))
  have c := (abs_le.mp (h j t))
  simp only at a
  linarith [b.1, b.2, c.1, c.2]

theorem OMA.kernel {n : ℕ} (F : Rows n) (hF : IsKernel F) : IsKernel (project F) := by
  obtain ⟨hb, hm, hl⟩ := hF
  refine ⟨fun i t => ?_, fun i t t' htt' => ?_, fun i => ?_⟩
  · have h1 := OMA.le_upper F i i t le_rfl
    have h2 := OMA.lower_le F i i t le_rfl
    have h3 : upper F i t ≤ 1 := OMA.upper_le F i t _ (fun j _ => (hb j t).2)
    have h4 : 0 ≤ lower F i t := OMA.le_lower F i t _ (fun j _ => (hb j t).1)
    have h5 := hb i t
    unfold project
    constructor <;> linarith [h5.1, h5.2]
  · have hu : upper F i t ≤ upper F i t' :=
      OMA.upper_le F i t _ (fun j hj => le_trans (hm j htt') (OMA.le_upper F i j t' hj))
    have hl' : lower F i t ≤ lower F i t' :=
      OMA.le_lower F i t' _ (fun j hj => le_trans (OMA.lower_le F i j t hj) (hm j htt'))
    show (upper F i t + lower F i t) / 2 ≤ (upper F i t' + lower F i t') / 2
    linarith
  · have h1 := OMA.le_upper F i i (Fin.last n) le_rfl
    have h2 := OMA.lower_le F i i (Fin.last n) le_rfl
    have h3 : upper F i (Fin.last n) ≤ 1 := OMA.upper_le F i _ _ (fun j _ => (hb j _).2)
    have h4 : 1 ≤ lower F i (Fin.last n) := OMA.le_lower F i _ _ (fun j _ => (hl j).ge)
    have h5 := hl i
    unfold project
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_164083.main := by
  intro n F hF
  refine ⟨OMA.kernel F hF, OMA.anti F, fun ε _ => ⟨⟨OMA.fwd F ε, OMA.back F _ ε (OMA.anti F)⟩, ?_⟩⟩
  intro G _ hG hW
  exact OMA.fwd F ε (OMA.back F G ε hG hW)
