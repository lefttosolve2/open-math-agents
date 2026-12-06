import OMAStatements.S_mo_193667

namespace OMA.S_mo_193667.Aux

open Matrix

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℚ R]

def Ev (p : ι → Bool) (grade : Bool → Submodule ℚ R) (A : Matrix ι ι R) : Prop :=
  ∀ i j, A i j ∈ grade (entryParity p i j)

theorem ev_mul (p : ι → Bool) (grade : Bool → Submodule ℚ R)
    (hmul : ∀ {a b : Bool} {x y : R}, x ∈ grade a → y ∈ grade b → x * y ∈ grade (xor a b))
    {A B : Matrix ι ι R} (hA : Ev p grade A) (hB : Ev p grade B) : Ev p grade (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  refine Submodule.sum_mem _ fun k _ => ?_
  have := hmul (hA i k) (hB k j)
  have e : xor (entryParity p i k) (entryParity p k j) = entryParity p i j := by
    simp only [entryParity]; cases p i <;> cases p j <;> cases p k <;> rfl
  rwa [e] at this

theorem ev_one (p : ι → Bool) (grade : Bool → Submodule ℚ R) (h1 : (1 : R) ∈ grade false) :
    Ev p grade (1 : Matrix ι ι R) := by
  intro i j
  by_cases h : i = j
  · subst h; simp [Matrix.one_apply, entryParity, h1]
  · simp [Matrix.one_apply, h]

theorem ev_pow (p : ι → Bool) (grade : Bool → Submodule ℚ R) (h1 : (1 : R) ∈ grade false)
    (hmul : ∀ {a b : Bool} {x y : R}, x ∈ grade a → y ∈ grade b → x * y ∈ grade (xor a b))
    {A : Matrix ι ι R} (hA : Ev p grade A) (n : ℕ) : Ev p grade (A ^ n) := by
  induction n with
  | zero => simpa using ev_one p grade h1
  | succ n ih => rw [pow_succ]; exact ev_mul p grade hmul ih hA

theorem st_mul (p : ι → Bool) (grade : Bool → Submodule ℚ R)
    (hcomm : ∀ {a b : Bool} {x y : R}, x ∈ grade a → y ∈ grade b →
      x * y = if a && b then -(y * x) else y * x)
    {A B : Matrix ι ι R} (hA : Ev p grade A) (hB : Ev p grade B) :
    superTranspose p (A * B) = superTranspose p B * superTranspose p A := by
  ext i j
  simp only [superTranspose, Matrix.mul_apply]
  rw [show (if p i && !p j then -∑ k, A j k * B k i else ∑ k, A j k * B k i)
      = ∑ k, (if p i && !p j then -(A j k * B k i) else A j k * B k i) by
    split_ifs <;> simp [Finset.sum_neg_distrib]]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := hcomm (hA j k) (hB k i)
  simp only [entryParity] at h
  cases hi : p i <;> cases hj : p j <;> cases hk : p k <;> simp only [hi, hj, hk] at h ⊢ <;>
    simp at h ⊢ <;> rw [h] <;> simp

theorem st_one (p : ι → Bool) : superTranspose p (1 : Matrix ι ι R) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [superTranspose]
  · have h' : j ≠ i := fun e => h e.symm
    simp [superTranspose, Matrix.one_apply, h, h']

theorem st_add (p : ι → Bool) (A B : Matrix ι ι R) :
    superTranspose p (A + B) = superTranspose p A + superTranspose p B := by
  ext i j; simp only [superTranspose, Matrix.add_apply]; split_ifs <;> abel

theorem st_smul (p : ι → Bool) (q : ℚ) (A : Matrix ι ι R) :
    superTranspose p (q • A) = q • superTranspose p A := by
  ext i j; simp only [superTranspose, Matrix.smul_apply]; split_ifs <;> simp [smul_neg]

theorem st_sum (p : ι → Bool) (s : Finset ℕ) (f : ℕ → Matrix ι ι R) :
    superTranspose p (∑ i ∈ s, f i) = ∑ i ∈ s, superTranspose p (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    ext i j; simp [superTranspose]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, st_add, ih]

end OMA.S_mo_193667.Aux

open OMA.S_mo_193667 OMA.S_mo_193667.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_193667.main := by
  intro ι R _ _ _ _ p grade h1 hmul hcomm J
  let G : Subgroup (Matrix ι ι R)ˣ :=
    { carrier := {u | Ev p grade (↑u : Matrix ι ι R) ∧ Ev p grade (↑u⁻¹ : Matrix ι ι R) ∧
        superTranspose p (↑u : Matrix ι ι R) * J * (↑u : Matrix ι ι R) = J}
      one_mem' := by
        refine ⟨?_, ?_, ?_⟩
        · simpa using ev_one p grade h1
        · simpa using ev_one p grade h1
        · simp [st_one]
      mul_mem' := by
        rintro u v ⟨hu1, hu2, hu3⟩ ⟨hv1, hv2, hv3⟩
        refine ⟨?_, ?_, ?_⟩
        · simpa using ev_mul p grade hmul hu1 hv1
        · rw [mul_inv_rev]; simpa using ev_mul p grade hmul hv2 hu2
        · simp only [Units.val_mul]
          rw [st_mul p grade hcomm hu1 hv1]
          calc superTranspose p ↑v * superTranspose p ↑u * J * (↑u * ↑v)
              = superTranspose p ↑v * (superTranspose p ↑u * J * ↑u) * ↑v := by
                simp only [mul_assoc]
            _ = J := by rw [hu3, hv3]
      inv_mem' := by
        rintro u ⟨hu1, hu2, hu3⟩
        refine ⟨hu2, by simpa using hu1, ?_⟩
        have key : superTranspose p (↑u⁻¹ : Matrix ι ι R) * superTranspose p (↑u : Matrix ι ι R) = 1 := by
          rw [← st_mul p grade hcomm hu1 hu2]; simp [st_one]
        calc superTranspose p (↑u⁻¹ : Matrix ι ι R) * J * ↑u⁻¹
            = superTranspose p (↑u⁻¹ : Matrix ι ι R) * (superTranspose p ↑u * J * ↑u) * ↑u⁻¹ := by
              rw [hu3]
          _ = (superTranspose p (↑u⁻¹ : Matrix ι ι R) * superTranspose p ↑u) * J *
                ((↑u : Matrix ι ι R) * ↑u⁻¹) := by simp only [mul_assoc]
          _ = J := by rw [key]; simp }
  refine ⟨G, fun u => Iff.rfl, ?_⟩
  intro X hX hXJ hnil
  obtain ⟨k, hk⟩ := hnil
  have hnil : IsNilpotent X := ⟨k, hk⟩
  have hk' : (-X) ^ k = 0 := by rw [neg_pow, hk, mul_zero]
  have hexp : ∀ Y : Matrix ι ι R, Ev p grade Y → Y ^ k = 0 → Ev p grade (IsNilpotent.exp Y) := by
    intro Y hY hYk i j
    rw [IsNilpotent.exp_eq_sum hYk, Matrix.sum_apply]
    refine Submodule.sum_mem _ fun n _ => ?_
    rw [Matrix.smul_apply]
    exact Submodule.smul_mem _ _ (ev_pow p grade h1 hmul hY n i j)
  have hnX : Ev p grade (-X) := fun i j => by
    rw [Matrix.neg_apply]; exact Submodule.neg_mem _ (hX i j)
  let u : (Matrix ι ι R)ˣ := ⟨IsNilpotent.exp X, IsNilpotent.exp (-X),
    IsNilpotent.exp_mul_exp_neg_self hnil, IsNilpotent.exp_neg_mul_exp_self hnil⟩
  refine ⟨u, ⟨hexp X hX hk, hexp (-X) hnX hk', ?_⟩, rfl, rfl⟩
  show superTranspose p (IsNilpotent.exp X) * J * IsNilpotent.exp X = J
  have hstpow : ∀ n : ℕ, superTranspose p (X ^ n) = superTranspose p X ^ n := by
    intro n
    induction n with
    | zero => simp [st_one]
    | succ n ih =>
      rw [pow_succ', st_mul p grade hcomm hX (ev_pow p grade h1 hmul hX n), ih, pow_succ]
  have hXJ' : superTranspose p X * J = J * (-X) := by
    rw [mul_neg]; exact eq_neg_of_add_eq_zero_left hXJ
  have hpowJ : ∀ n : ℕ, superTranspose p X ^ n * J = J * (-X) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, hXJ', mul_assoc, ← pow_succ']
  have hsum : superTranspose p (IsNilpotent.exp X) * J = J * IsNilpotent.exp (-X) := by
    rw [IsNilpotent.exp_eq_sum hk, IsNilpotent.exp_eq_sum hk', st_sum, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [st_smul, hstpow, smul_mul_assoc, hpowJ, mul_smul_comm]
  rw [hsum, mul_assoc, IsNilpotent.exp_neg_mul_exp_self hnil, mul_one]
