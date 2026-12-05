import OMAStatements.S_mo_84395
import Mathlib

namespace OMA.Aux84395
open OMA.S_mo_84395

/-- Generators of the attaching subcomplexes for the six vertex real projective plane. -/
def L : ℕ → Finset (Finset ℕ)
  | 1 => {{0}}
  | 2 => {{0, 1}}
  | 3 => {{0, 2}, {1}}
  | 4 => {{0, 3}, {1, 2}, {1, 3}}
  | 5 => {{0, 4}, {0, 1}, {2, 3}, {2, 4}, {1, 3}}
  | _ => ∅

def K5 : Finset (Finset ℕ) :=
  {∅, {0}, {1}, {2}, {3}, {4}, {5},
   {0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {1, 4}, {1, 5},
   {2, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5},
   {0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 1, 5},
   {1, 2, 4}, {2, 3, 5}, {1, 3, 4}, {2, 4, 5}, {1, 3, 5}}

def D : Finset (Finset ℕ) := {{1, 3}, {2, 4}, {3, 5}, {1, 4}, {2, 5}}

def z (s : Finset ℕ) : ℤ := boundary K5 (fun _ => 1) s / 2

def w (t : Finset ℕ) : ℤ :=
  ((D.filter (fun s => incidence s t = 1)).card : ℤ) -
    ((D.filter (fun s => incidence s t = -1)).card : ℤ)

theorem hK : stage L 5 = K5 := by decide +kernel

theorem hcyc : ∀ s ∈ K5, s.card = 1 → boundary K5 z s = 0 := by decide +kernel

theorem hc : ∀ s ∈ K5, s.card = 1 + 1 →
    boundary K5 (fun _ => 1) s = ((2 : ℕ) : ℤ) * z s := by decide +kernel

theorem hw : ∀ t ∈ K5, w t % 2 = 0 := by decide +kernel

theorem hz : (∑ s ∈ D, z s) % 2 = 1 := by decide +kernel

theorem hD : ∀ s ∈ D, s ∈ K5 ∧ s.card = 1 + 1 := by decide +kernel

theorem haux (a : ℤ) (b : Finset ℕ → ℤ) :
    ∑ s ∈ D, ∑ t ∈ K5.filter (fun t => incidence s t = a), b t =
      ∑ t ∈ K5, b t * ((D.filter (fun s => incidence s t = a)).card : ℤ) := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  ring

theorem hsum (b : Finset ℕ → ℤ) :
    ∑ s ∈ D, boundary K5 b s = ∑ t ∈ K5, b t * w t := by
  unfold boundary w
  rw [Finset.sum_sub_distrib, haux, haux, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

end OMA.Aux84395

theorem OMA.solution : type_of% @OMA.S_mo_84395.main := by
  intro h
  have h5 := h OMA.Aux84395.L 5
  rw [OMA.Aux84395.hK] at h5
  obtain ⟨b, hb⟩ := h5 1 OMA.Aux84395.z (Or.inr OMA.Aux84395.hcyc) 2 (by norm_num)
    ⟨fun _ => 1, OMA.Aux84395.hc⟩
  have h1 : ∑ s ∈ OMA.Aux84395.D, OMA.S_mo_84395.boundary OMA.Aux84395.K5 b s =
      ∑ s ∈ OMA.Aux84395.D, OMA.Aux84395.z s :=
    Finset.sum_congr rfl fun s hs =>
      hb s (OMA.Aux84395.hD s hs).1 (OMA.Aux84395.hD s hs).2
  rw [OMA.Aux84395.hsum] at h1
  have h2 : (2 : ℤ) ∣ ∑ t ∈ OMA.Aux84395.K5, b t * OMA.Aux84395.w t :=
    Finset.dvd_sum fun t ht =>
      Dvd.dvd.mul_left (Int.dvd_of_emod_eq_zero (OMA.Aux84395.hw t ht)) _
  rw [h1] at h2
  have h3 := Int.emod_eq_zero_of_dvd h2
  have h4 := OMA.Aux84395.hz
  omega
