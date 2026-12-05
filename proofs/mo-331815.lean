import OMAStatements.S_mo_331815
import Mathlib

open OMA.S_mo_331815

theorem OMA.aux_mem_radiusCoords (m : ℕ) (a : ℤ) :
    a ∈ radiusCoords m ↔ a.natAbs ^ 2 ≤ m := by
  unfold radiusCoords
  rw [Finset.mem_map]
  simp only [Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have h1 : ((i : ℤ) - (m.sqrt : ℤ)).natAbs ≤ m.sqrt := by omega
    calc ((i : ℤ) - (m.sqrt : ℤ)).natAbs ^ 2 ≤ m.sqrt ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ m := Nat.sqrt_le' m
  · intro h
    have h1 : a.natAbs ≤ m.sqrt := by
      rw [Nat.le_sqrt']
      exact h
    refine ⟨(a + m.sqrt).toNat, ?_, ?_⟩
    · omega
    · show (((a + m.sqrt).toNat : ℕ) : ℤ) - (m.sqrt : ℤ) = a
      omega

theorem OMA.aux_finite (n m : ℕ) : Finite (latticeBall n m) := by
  unfold latticeBall
  have hfin : {f : Fin n → ℤ | ∀ i, f i ∈ Set.Icc (-(m : ℤ)) (m : ℤ)}.Finite :=
    Set.Finite.pi' (fun _ => Set.finite_Icc _ _)
  have hsub : {x : Fin n → ℤ | (∑ i, (x i).natAbs ^ 2) ≤ m} ⊆
      {f : Fin n → ℤ | ∀ i, f i ∈ Set.Icc (-(m : ℤ)) (m : ℤ)} := by
    intro x hx i
    have hx' : (∑ j, (x j).natAbs ^ 2) ≤ m := hx
    have h1 : (x i).natAbs ^ 2 ≤ ∑ j, (x j).natAbs ^ 2 :=
      Finset.single_le_sum (f := fun j => (x j).natAbs ^ 2) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have h2 : (x i).natAbs ≤ (x i).natAbs ^ 2 := Nat.le_self_pow (by norm_num) _
    have h3 : (x i).natAbs ≤ m := le_trans h2 (le_trans h1 hx')
    rw [Set.mem_Icc]
    omega
  exact (hfin.subset hsub).to_subtype

theorem OMA.aux_fwd1 (n m : ℕ) (x : Fin (n + 1) → ℤ)
    (h : (∑ i, (x i).natAbs ^ 2) ≤ m) : x 0 ∈ radiusCoords m := by
  rw [OMA.aux_mem_radiusCoords]
  rw [Fin.sum_univ_succ] at h
  omega

theorem OMA.aux_fwd2 (n m : ℕ) (x : Fin (n + 1) → ℤ)
    (h : (∑ i, (x i).natAbs ^ 2) ≤ m) :
    (∑ i : Fin n, (x i.succ).natAbs ^ 2) ≤ m - (x 0).natAbs ^ 2 := by
  rw [Fin.sum_univ_succ] at h
  omega

theorem OMA.aux_bwd (n m : ℕ) (a : ℤ) (ha : a ∈ radiusCoords m) (y : Fin n → ℤ)
    (h : (∑ i, (y i).natAbs ^ 2) ≤ m - a.natAbs ^ 2) :
    (∑ i : Fin (n + 1), ((Fin.cons a y : Fin (n + 1) → ℤ) i).natAbs ^ 2) ≤ m := by
  rw [OMA.aux_mem_radiusCoords] at ha
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  omega

theorem OMA.aux_equiv (n m : ℕ) :
    Nonempty (latticeBall (n + 1) m ≃
      Σ a : ↥(radiusCoords m), latticeBall n (m - (a : ℤ).natAbs ^ 2)) := by
  refine ⟨{
    toFun := fun x => ⟨⟨x.1 0, OMA.aux_fwd1 n m x.1 x.2⟩,
      ⟨fun i => x.1 i.succ, OMA.aux_fwd2 n m x.1 x.2⟩⟩
    invFun := fun p => ⟨Fin.cons p.1.1 p.2.1, OMA.aux_bwd n m p.1.1 p.1.2 p.2.1 p.2.2⟩
    left_inv := ?_
    right_inv := ?_ }⟩
  · rintro ⟨x, hx⟩
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp
  · rintro ⟨⟨a, ha⟩, ⟨y, hy⟩⟩
    rfl

theorem OMA.aux_card (n : ℕ) : ∀ m : ℕ, Nat.card (latticeBall n m) = ballCount n m := by
  induction n with
  | zero =>
    intro m
    have hb : ballCount 0 m = 1 := by simp [ballCount]
    rw [hb, Nat.card_eq_one_iff_unique]
    refine ⟨⟨?_⟩, ⟨⟨fun i => i.elim0, by simp⟩⟩⟩
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    apply Subtype.ext
    funext i
    exact i.elim0
  | succ n ih =>
    intro m
    obtain ⟨e⟩ := OMA.aux_equiv n m
    have : ∀ a : ↥(radiusCoords m), Finite (latticeBall n (m - (a : ℤ).natAbs ^ 2)) :=
      fun a => OMA.aux_finite _ _
    rw [Nat.card_congr e, Nat.card_sigma]
    rw [Finset.sum_coe_sort (radiusCoords m)
      (fun a => Nat.card (latticeBall n (m - a.natAbs ^ 2)))]
    have hb : ballCount (n + 1) m = ∑ a ∈ radiusCoords m, ballCount n (m - a.natAbs ^ 2) := by
      simp [ballCount]
    rw [hb]
    exact Finset.sum_congr rfl (fun a _ => ih _)

theorem OMA.solution : type_of% @OMA.S_mo_331815.main := by
  intro n m
  have := OMA.aux_finite n m
  exact ⟨⟨Fintype.ofFinite _⟩, OMA.aux_card n m⟩
