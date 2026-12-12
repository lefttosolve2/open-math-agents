import OMAStatements.S_mo_272816

/-!
A parity obstruction for Basak’s literal coordinate-frame definition. The
three-qubit Mermin pentagram yields the Kernaghan–Peres 40-ray configuration.
The 36-ray, 11-basis parity construction is described by Waegell and Aravind,
https://arxiv.org/abs/1205.5015. Here it is realized by integer E8 vectors
of squared norm four. The kernel checks the lattice parity, all inner
products and all incidence multiplicities directly from the two tables.
-/

namespace E8Parity

def ray : Fin 36 → Fin 8 → ℤ :=
  ![![0, 0, 0, 0, 0, 0, 0, 2],
  ![0, 0, 0, 0, 0, 0, 2, 0],
  ![0, 0, 0, 0, 0, 2, 0, 0],
  ![0, 0, 0, 0, 1, -1, -1, 1],
  ![0, 0, 0, 0, 1, -1, 1, -1],
  ![0, 0, 0, 0, 1, 1, -1, -1],
  ![0, 0, 0, 0, 1, 1, 1, 1],
  ![0, 0, 0, 0, 2, 0, 0, 0],
  ![0, 0, 0, 2, 0, 0, 0, 0],
  ![0, 0, 1, -1, 0, 0, -1, 1],
  ![0, 0, 1, 1, 0, 0, -1, -1],
  ![0, 0, 1, 1, 0, 0, 1, 1],
  ![0, 0, 2, 0, 0, 0, 0, 0],
  ![0, 1, -1, 0, -1, 0, 0, -1],
  ![0, 1, -1, 0, 1, 0, 0, 1],
  ![0, 1, 0, -1, 0, -1, 0, 1],
  ![0, 1, 0, -1, 0, 1, 0, -1],
  ![0, 1, 0, 1, 0, -1, 0, -1],
  ![0, 1, 0, 1, 0, 1, 0, 1],
  ![0, 1, 1, 0, -1, 0, 0, 1],
  ![0, 1, 1, 0, 1, 0, 0, -1],
  ![0, 2, 0, 0, 0, 0, 0, 0],
  ![1, -1, -1, 1, 0, 0, 0, 0],
  ![1, -1, 0, 0, -1, 1, 0, 0],
  ![1, -1, 0, 0, 1, -1, 0, 0],
  ![1, -1, 1, -1, 0, 0, 0, 0],
  ![1, 0, -1, 0, 1, 0, -1, 0],
  ![1, 0, 0, -1, 0, 1, 1, 0],
  ![1, 0, 0, 1, 0, -1, 1, 0],
  ![1, 0, 0, 1, 0, 1, -1, 0],
  ![1, 0, 1, 0, -1, 0, -1, 0],
  ![1, 0, 1, 0, 1, 0, 1, 0],
  ![1, 1, -1, -1, 0, 0, 0, 0],
  ![1, 1, 0, 0, -1, -1, 0, 0],
  ![1, 1, 0, 0, 1, 1, 0, 0],
  ![2, 0, 0, 0, 0, 0, 0, 0]]

def basis : Fin 11 → Fin 8 → Fin 36 :=
  ![![0, 1, 2, 7, 8, 12, 21, 35],
  ![0, 1, 8, 12, 23, 24, 33, 34],
  ![1, 2, 8, 13, 14, 19, 20, 35],
  ![1, 7, 12, 15, 16, 17, 18, 35],
  ![3, 4, 5, 6, 8, 12, 21, 35],
  ![3, 4, 10, 11, 22, 25, 33, 34],
  ![3, 5, 17, 18, 22, 30, 31, 32],
  ![3, 6, 19, 20, 25, 28, 29, 32],
  ![9, 10, 16, 18, 23, 26, 31, 33],
  ![9, 11, 14, 20, 24, 27, 29, 33],
  ![13, 15, 18, 20, 26, 27, 28, 30]]

end E8Parity

namespace E8Parity
open OMA.S_mo_272816

def v (r : Fin 36) : Fin 8 → ℝ := fun j => (ray r j : ℝ)

private theorem evenCoords : ∀ r, (∑ j, ray r j) % 2 = 0 := by decide +kernel

private theorem norms : ∀ r, (∑ j, ray r j * ray r j) = 4 := by decide +kernel

private theorem orth : ∀ (b : Fin 11) (i j : Fin 8), i ≠ j →
    (∑ k, ray (basis b i) k * ray (basis b j) k) = 0 := by decide +kernel

private theorem lattice (r : Fin 36) : v r ∈ E8 := by
  refine ⟨Or.inl (fun j => ⟨ray r j,rfl⟩), (∑ j, ray r j)/2, ?_⟩
  have h := evenCoords r
  have e : ∑ j, ray r j = 2*((∑ j, ray r j)/2) := by omega
  unfold v
  exact_mod_cast e

private theorem lengthSq (r : Fin 36) : nrm (v r) = 4 := by
  unfold nrm ip v
  exact_mod_cast norms r

private theorem perp (b : Fin 11) {i j : Fin 8} (ne : i ≠ j) :
    ip (v (basis b i)) (v (basis b j)) = 0 := by
  unfold ip v
  exact_mod_cast orth b i j ne

def frame (b : Fin 11) : Set (Fin 8 → ℝ) :=
  {w | ∃ i, w = v (basis b i) ∨ w = -v (basis b i)}

private theorem isFrame (b : Fin 11) : IsFrame (frame b) :=
  ⟨fun i => v (basis b i), fun _ => ⟨lattice _,lengthSq _⟩,
    fun _ _ h => perp b h, rfl⟩

private theorem index_eq (b : Fin 11) {i j : Fin 8}
    (h : v (basis b i) = v (basis b j) ∨ v (basis b i) = -v (basis b j)) : i = j := by
  by_contra ne
  have p := perp b ne
  have l := lengthSq (basis b j)
  change ip _ _ = 4 at l
  rcases h with h|h
  · rw [h] at p
    linarith
  · rw [h] at p
    simp only [ip,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib] at p l
    linarith

private theorem one (S : Set (Fin 8 → ℝ)) (nice : IsNiceChoice S) (b : Fin 11) :
    ∃! i : Fin 8, v (basis b i) ∈ S ∨ -v (basis b i) ∈ S := by
  obtain ⟨w,⟨⟨i,hi⟩,mem⟩,uniq⟩ := nice.2.2.2.2.2 _ (isFrame b)
  refine ⟨i, ?_, ?_⟩
  · rcases hi with e|e <;> rw [e] at mem <;> tauto
  · intro j hj
    apply index_eq b
    rcases hj with hj|hj
    · have ej := uniq _ ⟨⟨j,Or.inl rfl⟩,hj⟩
      rcases hi with hi|hi <;> rw [hi] at ej <;> tauto
    · have ej := uniq _ ⟨⟨j,Or.inr rfl⟩,hj⟩
      rcases hi with hi|hi
      · right
        rw [← hi, ← ej, neg_neg]
      · left
        rw [hi] at ej
        exact neg_inj.mp ej

private theorem parity : ∀ r : Fin 36,
    (∑ b : Fin 11, ∑ j : Fin 8, if basis b j = r then (1 : ℤ) else 0) % 2 = 0 := by
  decide +kernel

theorem impossible (S : Set (Fin 8 → ℝ)) (nice : IsNiceChoice S) : False := by
  classical
  let val : Fin 36 → ℤ := fun r => if v r ∈ S ∨ -v r ∈ S then 1 else 0
  have line (b : Fin 11) : ∑ j, val (basis b j) = 1 := by
    obtain ⟨i,hi,unique⟩ := one S nice b
    rw [Finset.sum_eq_single i]
    · simp [val,hi]
    · intro j _ ne
      exact if_neg (fun h => ne (unique j h))
    · simp
  let count : Fin 36 → ℤ := fun r => ∑ b : Fin 11, ∑ j : Fin 8,
    if basis b j = r then (1 : ℤ) else 0
  have expand (b : Fin 11) (j : Fin 8) : val (basis b j) =
      ∑ r : Fin 36, (if basis b j = r then (1 : ℤ) else 0) * val r := by simp
  have count_eq : (11 : ℤ) = ∑ r, count r * val r := by
    calc
      (11 : ℤ) = ∑ b : Fin 11, (1 : ℤ) := by simp
      _ = ∑ b : Fin 11, ∑ j, val (basis b j) := by simp_rw [line]
      _ = _ := by
        simp_rw [expand]
        dsimp [count]
        simp_rw [Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.sum_comm]
  have two (r : Fin 36) : 2 ∣ count r := Int.dvd_of_emod_eq_zero (parity r)
  have total : 2 ∣ (11 : ℤ) := count_eq ▸ Finset.dvd_sum fun r _ => dvd_mul_of_dvd_left (two r) _
  omega

end E8Parity

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_272816.main) := by
  rintro ⟨⟨S,hS⟩,_⟩
  exact E8Parity.impossible S hS
