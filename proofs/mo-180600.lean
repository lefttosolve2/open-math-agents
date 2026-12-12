import OMAStatements.S_mo_180600
import Mathlib

open OMA.S_mo_180600
open scoped BigOperators

namespace OMA.P_mo_180600

def bit (b : Bool) : ℤ := if b then 1 else 0

lemma sum_eq (n : ℕ) (a : Fin n → ℤ) : finSum n a = ∑ i, a i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [finSum, Fin.sum_univ_castSucc, ih, show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from Fin.ext rfl]

lemma count_eq (n : ℕ) (p : Fin n → Bool) : (finCount n p : ℤ) = ∑ i, bit (p i) := by
  induction n with
  | zero => simp [finCount]
  | succ n ih =>
    rw [finCount, Nat.cast_add, Fin.sum_univ_castSucc, ih]
    rw [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from Fin.ext rfl]
    congr 1
    cases p (Fin.last n) <;> rfl

def pent (M : PlanarCubicMap) (f : Fin M.F) : ℤ := bit (isPentagon M f)

lemma pent_eq (M : PlanarCubicMap) (f : Fin M.F) :
    pent M f = if M.sides f = 5 then 1 else 0 := by
  simp [pent, bit, isPentagon]

lemma cycleBound (M : PlanarCubicMap)
    (h : ∀ u v, M.adj u v = true → M.sides u = 5 → M.sides v ≠ 5)
    (f : Fin M.F) (hf : 2 ≤ M.sides f) : 2 * pentNeighbors M f ≤ M.sides f := by
  letI : NeZero (M.sides f) := ⟨by omega⟩
  let e : Fin (M.sides f) ≃ Fin (M.sides f) := Equiv.addRight ⟨1, by omega⟩
  let w := fun k => pent M (M.nbr f k)
  have hb (k) : w k + w (e k) ≤ 1 := by
    have ha : M.adj (M.nbr f k) (M.nbr f (e k)) = true := M.trivalent_cycle f k
    dsimp [w]
    rw [pent_eq, pent_eq]
    split_ifs with h₁ h₂ h₂
    · exact (h _ _ ha h₁ h₂).elim
    all_goals omega
  have hs := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hb k)
  rw [Finset.sum_add_distrib, e.sum_comp w] at hs
  have hc := count_eq (M.sides f) (fun k => isPentagon M (M.nbr f k))
  change (pentNeighbors M f : ℤ) = ∑ k, w k at hc
  rw [← hc] at hs
  simp at hs
  omega

lemma adjSum (M : PlanarCubicMap) (u : Fin M.F) (w : Fin M.F → ℤ) :
    (∑ v, if M.adj u v then w v else 0) = ∑ k, w (M.nbr u k) := by
  classical
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun k _ => M.nbr u k) ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (M.adj_iff _ _).mpr ⟨k, rfl⟩⟩
  · exact fun a _ b _ hab => M.nbr_inj u a b hab
  · intro v hv
    obtain ⟨k, hk⟩ := (M.adj_iff _ _).mp (Finset.mem_filter.mp hv).2
    exact ⟨k, Finset.mem_univ _, hk⟩
  · intros
    rfl

lemma total (M : PlanarCubicMap) :
    (∑ u, (pentNeighbors M u : ℤ)) = ∑ v, (5 : ℤ) * pent M v := by
  simp only [pentNeighbors, count_eq]
  change (∑ u, ∑ k, pent M (M.nbr u k)) = _
  simp_rw [← adjSum M _ (pent M)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  simp_rw [fun u => M.adj_symm u v, adjSum M v (fun _ => pent M v)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pent_eq]
  split_ifs with hv <;> simp [hv]

lemma unavoidable (M : PlanarCubicMap) (hs : noSmallFaces M) :
    ∃ u v, M.adj u v = true ∧ M.sides u = 5 ∧ M.sides v ≤ 6 := by
  by_contra! h
  have hzero (f : Fin M.F) (hf : M.sides f ≤ 6) : (pentNeighbors M f : ℤ) = 0 := by
    rw [pentNeighbors, count_eq]
    apply Finset.sum_eq_zero
    intro k _
    have ha := (M.adj_iff f (M.nbr f k)).mpr ⟨k, rfl⟩
    rw [M.adj_symm] at ha
    exact (pent_eq M (M.nbr f k)).trans (if_neg (fun hp => by have := h _ _ ha hp; omega))
  have hb (f : Fin M.F) :
      5 * (6 - (M.sides f : ℤ)) + (pentNeighbors M f : ℤ) - 5 * pent M f ≤ 0 := by
    have hf := hs f
    rw [pent_eq]
    by_cases hl : M.sides f ≤ 6
    · rw [hzero f hl]
      split_ifs <;> omega
    · have hc := cycleBound M (fun u v huv hu hv => by have := h u v huv hu; omega) f (by omega)
      rw [if_neg (by omega)]
      omega
  have hc := Finset.sum_le_sum (fun f (_ : f ∈ Finset.univ) => hb f)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, total, ← Finset.mul_sum,
    ← sum_eq, M.euler] at hc
  simp at hc

def cubeNbr : Fin 6 → Fin 4 → Fin 6 :=
  ![![1,2,3,4], ![0,2,5,4], ![0,3,5,1], ![0,4,5,2], ![0,1,5,3], ![1,2,3,4]]

def icoNbr : Fin 12 → Fin 5 → Fin 12 :=
  ![![1,2,3,4,5], ![0,2,6,10,5], ![0,3,7,6,1], ![0,4,8,7,2],
    ![0,5,9,8,3], ![0,1,10,9,4], ![11,10,1,2,7], ![11,6,2,3,8],
    ![11,7,3,4,9], ![11,8,4,5,10], ![11,9,5,1,6], ![6,7,8,9,10]]

def edge {n d : ℕ} (nb : Fin n → Fin d → Fin n) (u v : Fin n) : Bool :=
  decide (∃ k, nb u k = v)

def regular {n d : ℕ} (nb : Fin n → Fin d → Fin n) (hd : 1 ≤ d)
    (hs : ∀ u v, edge nb u v = edge nb v u) (hr : ∀ u, edge nb u u = false)
    (hi : ∀ u a b, nb u a = nb u b → a = b)
    (ht : ∀ u (k : Fin d), edge nb (nb u k) (nb u ⟨(k.val + 1) % d, Nat.mod_lt _ hd⟩) = true)
    (he : finSum n (fun _ => (6 : ℤ) - d) = 12) : PlanarCubicMap :=
  ⟨n, fun _ => d, edge nb, nb, fun _ => hd, hs, hr, hi, by intros; simp [edge], ht, he⟩

def cube : PlanarCubicMap := regular cubeNbr (by decide) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def ico : PlanarCubicMap := regular icoNbr (by decide) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OMA.P_mo_180600

open OMA.P_mo_180600

theorem OMA.solution : type_of% @OMA.S_mo_180600.main := by
  refine ⟨?_, ?_, cycleBound, unavoidable, ⟨cube, rfl, fun _ => rfl⟩, ⟨ico, rfl, ?_, ?_, ?_⟩⟩
  · intro M
    by_contra! h
    have hh := Finset.sum_nonpos (fun f (_ : f ∈ Finset.univ) =>
      show (6 : ℤ) - M.sides f ≤ 0 by have := h f; omega)
    rw [← sum_eq, M.euler] at hh
    norm_num at hh
  · intro M h
    have hh := Finset.sum_le_sum (fun f (_ : f ∈ Finset.univ) =>
      show (6 : ℤ) - M.sides f ≤ pent M f by
        have := h f
        rw [pent_eq]
        split_ifs <;> omega)
    rw [← sum_eq, M.euler] at hh
    change 12 ≤ ∑ f, bit (isPentagon M f) at hh
    rw [← count_eq] at hh
    omega
  · intro f
    exact le_rfl
  · decide +kernel
  · intro u v _ hv
    have he : (5 : ℕ) = 6 := hv.2
    omega
