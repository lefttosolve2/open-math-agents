import OMAReductions.R_erdos_558_R3

/-!
# Explicit bounds for `R k 2 2` (`erdos-558.R3.H1`)

Proves for all `k : ℕ`:
1. `R k 2 2 ≤ k ^ 2 + k + 2` by double counting monochromatic ordered cherries and applying
   Cauchy-Schwarz over the `k` color classes at each vertex.
2. `∀ p : ℕ, p.Prime → p ≤ k → p ^ 2 < R k 2 2` using the symmetric `p`-coloring
   `((a, b), (x, y)) ↦ a * x + b + y` on `ZMod p × ZMod p`, which has no monochromatic `K_{2,2}`.
-/

namespace OMA.P_erdos_558_R3_H1

open OMA.S_erdos_558

private lemma cauchy_schwarz_nat {k : ℕ} (f : Fin k → ℕ) :
    (∑ i : Fin k, f i) ^ 2 ≤ k * ∑ i : Fin k, (f i) ^ 2 := by
  have hZ : (0 : ℤ) ≤ ∑ i : Fin k, ∑ j : Fin k, ((f i : ℤ) - (f j : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ i : Fin k, ∑ j : Fin k, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
      2 * (k : ℤ) * (∑ i : Fin k, (f i : ℤ) ^ 2) - 2 * (∑ i : Fin k, (f i : ℤ)) ^ 2 := by
    have hpt : ∀ i j : Fin k, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
        (f i : ℤ) ^ 2 - 2 * ((f i : ℤ) * (f j : ℤ)) + (f j : ℤ) ^ 2 := fun i j => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [sq]
    ring
  have hineq : (∑ i : Fin k, (f i : ℤ)) ^ 2 ≤ (k : ℤ) * ∑ i : Fin k, (f i : ℤ) ^ 2 := by
    linarith
  exact_mod_cast hineq

private lemma forces_upper (k : ℕ) : Forces k 2 2 (k ^ 2 + k + 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro c
    exact (c s(⟨0, by decide⟩, ⟨0, by decide⟩)).elim0
  · set n : ℕ := k ^ 2 + k + 2
    intro c
    by_contra hno
    let I : Fin n → Fin n → Fin n → Fin k → ℕ :=
      fun u v w i => if v ≠ w ∧ u ≠ v ∧ u ≠ w ∧ c s(u, v) = i ∧ c s(u, w) = i then 1 else 0
    let d : Fin n → Fin k → ℕ :=
      fun u i => ∑ v : Fin n, if u ≠ v ∧ c s(u, v) = i then 1 else 0
    let Total : ℕ := ∑ u : Fin n, ∑ i : Fin k, ∑ v : Fin n, ∑ w : Fin n, I u v w i
    have hd_sum (u : Fin n) : ∑ i : Fin k, d u i = n - 1 := by
      dsimp only [d]
      rw [Finset.sum_comm]
      have hinner (v : Fin n) :
          (∑ i : Fin k, if u ≠ v ∧ c s(u, v) = i then 1 else 0) = if u ≠ v then 1 else 0 := by
        by_cases huv : u = v
        · simp [huv]
        · simp [huv]
      simp_rw [hinner]
      have hfilt : (∑ v : Fin n, if u ≠ v then (1 : ℕ) else 0) = (Finset.univ.erase u).card := by
        rw [← Finset.card_filter]
        congr 1
        ext v
        simp [ne_comm]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    have hlow_ui (u : Fin n) (i : Fin k) :
        (∑ v : Fin n, ∑ w : Fin n, I u v w i) + d u i = (d u i) ^ 2 := by
      have hpt (v w : Fin n) :
          I u v w i + (if v = w ∧ u ≠ v ∧ c s(u, v) = i then 1 else 0) =
            (if u ≠ v ∧ c s(u, v) = i then 1 else 0) *
              (if u ≠ w ∧ c s(u, w) = i then 1 else 0) := by
        dsimp only [I]
        by_cases hvw : v = w
        · subst hvw
          by_cases huv : u = v <;> by_cases hcv : c s(u, v) = i <;> simp [huv, hcv]
        · by_cases huv : u = v <;> by_cases huw : u = w <;>
            by_cases hcv : c s(u, v) = i <;> by_cases hcw : c s(u, w) = i <;>
            simp [hvw, huv, huw, hcv, hcw]
      have hdiag :
          ∑ v : Fin n, ∑ w : Fin n, (if v = w ∧ u ≠ v ∧ c s(u, v) = i then (1 : ℕ) else 0) =
            d u i := by
        dsimp only [d]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h : u ≠ v ∧ c s(u, v) = i
        · simp [h.1, h.2]
        · simp [h]
      have hprod :
          ∑ v : Fin n, ∑ w : Fin n,
              (if u ≠ v ∧ c s(u, v) = i then (1 : ℕ) else 0) *
                (if u ≠ w ∧ c s(u, w) = i then (1 : ℕ) else 0) =
            (d u i) ^ 2 := by
        rw [sq]
        dsimp only [d]
        rw [Finset.sum_mul_sum]
      calc
        (∑ v : Fin n, ∑ w : Fin n, I u v w i) + d u i
            = (∑ v : Fin n, ∑ w : Fin n, I u v w i) +
                ∑ v : Fin n, ∑ w : Fin n, (if v = w ∧ u ≠ v ∧ c s(u, v) = i then 1 else 0) := by
              rw [hdiag]
        _ = ∑ v : Fin n, ∑ w : Fin n,
              (I u v w i + (if v = w ∧ u ≠ v ∧ c s(u, v) = i then 1 else 0)) := by
              simp_rw [← Finset.sum_add_distrib]
        _ = ∑ v : Fin n, ∑ w : Fin n,
              (if u ≠ v ∧ c s(u, v) = i then 1 else 0) *
                (if u ≠ w ∧ c s(u, w) = i then 1 else 0) := by
              simp_rw [hpt]
        _ = (d u i) ^ 2 := hprod
    have hlow : n * (n - 1) ^ 2 ≤ k * (Total + n * (n - 1)) := by
      have hsum_eq : Total + n * (n - 1) = ∑ u : Fin n, ∑ i : Fin k, (d u i) ^ 2 := by
        have hdn : n * (n - 1) = ∑ u : Fin n, ∑ i : Fin k, d u i := by
          simp_rw [hd_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [hdn]
        dsimp only [Total]
        simp_rw [← Finset.sum_add_distrib, hlow_ui]
      rw [hsum_eq, Finset.mul_sum]
      calc
        n * (n - 1) ^ 2 = ∑ _u : Fin n, (n - 1) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∑ u : Fin n, k * ∑ i : Fin k, (d u i) ^ 2 := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [← hd_sum u]
          exact cauchy_schwarz_nat (d u)
    have hpair_le (v w : Fin n) (i : Fin k) :
        ∑ u : Fin n, I u v w i ≤ if v ≠ w then 1 else 0 := by
      by_cases hvw : v = w
      · subst hvw
        simp [I]
      · rw [if_pos hvw]
        let M : Finset (Fin n) :=
          Finset.univ.filter fun u => u ≠ v ∧ u ≠ w ∧ c s(u, v) = i ∧ c s(u, w) = i
        have hMeq : ∑ u : Fin n, I u v w i = M.card := by
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp [I, hvw]
        rw [hMeq]
        refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ => ?_
        by_contra hne
        obtain ⟨_, hu1v, hu1w, hc1v, hc1w⟩ := Finset.mem_filter.mp hu₁
        obtain ⟨_, hu2v, hu2w, hc2v, hc2w⟩ := Finset.mem_filter.mp hu₂
        apply hno
        refine ⟨i, {u₁, u₂}, {v, w}, ?_, Finset.card_pair hne, Finset.card_pair hvw, ?_⟩
        · rw [Finset.disjoint_left]
          intro x hxS hxT
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxS hxT
          rcases hxS with rfl | rfl <;> rcases hxT with rfl | rfl <;> contradiction
        · intro u hu x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hx
          rcases hu with rfl | rfl <;> rcases hx with rfl | rfl <;> assumption
    have hup : Total ≤ k * n * (n - 1) := by
      have hre : Total = ∑ v : Fin n, ∑ w : Fin n, ∑ i : Fin k, ∑ u : Fin n, I u v w i := by
        dsimp only [Total]
        rw [Finset.sum_comm]
        have s1 : ∀ i : Fin k, ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, I u v w i =
            ∑ v : Fin n, ∑ w : Fin n, ∑ u : Fin n, I u v w i := by
          intro i
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          exact Finset.sum_comm
        simp_rw [s1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        exact Finset.sum_comm
      rw [hre]
      calc
        ∑ v : Fin n, ∑ w : Fin n, ∑ i : Fin k, ∑ u : Fin n, I u v w i
            ≤ ∑ v : Fin n, ∑ w : Fin n, ∑ _i : Fin k, (if v ≠ w then 1 else 0) := by
              refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ =>
                Finset.sum_le_sum fun i _ => hpair_le v w i
        _ = ∑ v : Fin n, ∑ w : Fin n, (if v ≠ w then k else 0) := by
              refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
              by_cases hvw : v = w <;> simp [hvw]
        _ = ∑ v : Fin n, (n - 1) * k := by
              refine Finset.sum_congr rfl fun v _ => ?_
              have hf : (∑ w : Fin n, if v ≠ w then k else 0) = (Finset.univ.erase v).card * k := by
                rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
                congr 2
                ext w
                simp [ne_comm]
              rw [hf, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
        _ = k * n * (n - 1) := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
              ring
    have hcomb : n * (n - 1) ^ 2 ≤ k * (k * n * (n - 1) + n * (n - 1)) :=
      le_trans hlow (Nat.mul_le_mul_left k (Nat.add_le_add_right hup _))
    have hn1 : n - 1 = k ^ 2 + k + 1 := by omega
    rw [hn1] at hcomb
    have hnpos : 0 < n := by omega
    nlinarith

private lemma forces_mono {k s t m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (hf : Forces k s t m₁) :
    Forces k s t m₂ := by
  intro c
  let emb : Fin m₁ → Fin m₂ := Fin.castLE hle
  have hemb : Function.Injective emb := Fin.castLE_injective hle
  let c' : Sym2 (Fin m₁) → Fin k := fun e => c (Sym2.map emb e)
  obtain ⟨i, S, T, hdisj, hS, hT, hmono⟩ := hf c'
  refine ⟨i, S.image emb, T.image emb, ?_, (Finset.card_image_of_injective S hemb).trans hS,
    (Finset.card_image_of_injective T hemb).trans hT, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxS hxT
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxS
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hxT
    exact Finset.disjoint_left.mp hdisj ha ((hemb hab.symm) ▸ hb)
  · intro u hu v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    simpa [c', Sym2.map_mk] using hmono a ha b hb

private lemma not_forces_prime_sq {k p : ℕ} (hp : p.Prime) (hpk : p ≤ k) :
    ¬ Forces k 2 2 (p ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let decode : Fin (p ^ 2) → ZMod p × ZMod p :=
    fun v => (((v.val / p : ℕ) : ZMod p), ((v.val % p : ℕ) : ZMod p))
  have hdec_inj : Function.Injective decode := by
    intro u v huv
    have h1 : ((u.val / p : ℕ) : ZMod p) = ((v.val / p : ℕ) : ZMod p) := congrArg Prod.fst huv
    have h2 : ((u.val % p : ℕ) : ZMod p) = ((v.val % p : ℕ) : ZMod p) := congrArg Prod.snd huv
    have hu_div : u.val / p < p := Nat.div_lt_of_lt_mul (by simpa [sq] using u.isLt)
    have hv_div : v.val / p < p := Nat.div_lt_of_lt_mul (by simpa [sq] using v.isLt)
    have hu_mod : u.val % p < p := Nat.mod_lt u.val hp.pos
    have hv_mod : v.val % p < p := Nat.mod_lt v.val hp.pos
    have hdiv_eq : u.val / p = v.val / p := by
      have hv1 := congrArg ZMod.val h1
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hu_div,
        Nat.mod_eq_of_lt hv_div] at hv1
    have hmod_eq : u.val % p = v.val % p := by
      have hv2 := congrArg ZMod.val h2
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hu_mod,
        Nat.mod_eq_of_lt hv_mod] at hv2
    apply Fin.ext
    have hu_rec := Nat.div_add_mod u.val p
    have hv_rec := Nat.div_add_mod v.val p
    rw [← hu_rec, ← hv_rec, hdiv_eq, hmod_eq]
  let colZ : Fin (p ^ 2) → Fin (p ^ 2) → ZMod p :=
    fun u v => (decode u).1 * (decode v).1 + (decode u).2 + (decode v).2
  have hcolZ_symm (u v : Fin (p ^ 2)) : colZ u v = colZ v u := by
    dsimp only [colZ]
    ring
  let colPair : Fin (p ^ 2) → Fin (p ^ 2) → Fin k :=
    fun u v => ⟨(colZ u v).val, lt_of_lt_of_le (ZMod.val_lt _) hpk⟩
  have hcolPair_symm (u v : Fin (p ^ 2)) : colPair u v = colPair v u := by
    apply Fin.ext
    exact congrArg ZMod.val (hcolZ_symm u v)
  let c : Sym2 (Fin (p ^ 2)) → Fin k := Sym2.lift ⟨colPair, hcolPair_symm⟩
  intro hf
  obtain ⟨i, S, T, _, hS, hT, hmono⟩ := hf c
  obtain ⟨u₁, u₂, hu_ne, rfl⟩ := Finset.card_eq_two.mp hS
  obtain ⟨v₁, v₂, hv_ne, rfl⟩ := Finset.card_eq_two.mp hT
  have heqZ (u v u' v' : Fin (p ^ 2))
      (h1 : c s(u, v) = i) (h2 : c s(u', v') = i) : colZ u v = colZ u' v' := by
    apply ZMod.val_injective p
    have hval : (colPair u v).val = (colPair u' v').val :=
      congrArg Fin.val (h1.trans h2.symm)
    exact hval
  have h11 : c s(u₁, v₁) = i := hmono u₁ (by simp) v₁ (by simp)
  have h12 : c s(u₁, v₂) = i := hmono u₁ (by simp) v₂ (by simp)
  have h21 : c s(u₂, v₁) = i := hmono u₂ (by simp) v₁ (by simp)
  have h22 : c s(u₂, v₂) = i := hmono u₂ (by simp) v₂ (by simp)
  have e1 : colZ u₁ v₁ = colZ u₂ v₁ := heqZ u₁ v₁ u₂ v₁ h11 h21
  have e2 : colZ u₁ v₂ = colZ u₂ v₂ := heqZ u₁ v₂ u₂ v₂ h12 h22
  have e3 : colZ u₁ v₁ = colZ u₁ v₂ := heqZ u₁ v₁ u₁ v₂ h11 h12
  dsimp only [colZ] at e1 e2 e3
  have hsub1 : ((decode u₁).1 - (decode u₂).1) * (decode v₁).1 +
      ((decode u₁).2 - (decode u₂).2) = 0 := by linear_combination e1
  have hsub2 : ((decode u₁).1 - (decode u₂).1) * (decode v₂).1 +
      ((decode u₁).2 - (decode u₂).2) = 0 := by linear_combination e2
  have hprod : ((decode u₁).1 - (decode u₂).1) * ((decode v₁).1 - (decode v₂).1) = 0 := by
    linear_combination hsub1 - hsub2
  rcases mul_eq_zero.mp hprod with ha | hx
  · have ha' : (decode u₁).1 = (decode u₂).1 := sub_eq_zero.mp ha
    have hb' : (decode u₁).2 = (decode u₂).2 := by
      rw [ha, zero_mul, zero_add] at hsub1
      exact sub_eq_zero.mp hsub1
    exact hu_ne (hdec_inj (Prod.ext ha' hb'))
  · have hx' : (decode v₁).1 = (decode v₂).1 := sub_eq_zero.mp hx
    have hy' : (decode v₁).2 = (decode v₂).2 := by
      rw [hx'] at e3
      linear_combination e3
    exact hv_ne (hdec_inj (Prod.ext hx' hy'))

end OMA.P_erdos_558_R3_H1

theorem OMA.solution : OMA.R_erdos_558_R3.H1 := by
  intro k
  have hup : OMA.S_erdos_558.Forces k 2 2 (k ^ 2 + k + 2) :=
    OMA.P_erdos_558_R3_H1.forces_upper k
  refine ⟨Nat.sInf_le hup, ?_⟩
  intro p hp hpk
  have hne : {m : ℕ | OMA.S_erdos_558.Forces k 2 2 m}.Nonempty := ⟨k ^ 2 + k + 2, hup⟩
  have hmem : OMA.S_erdos_558.Forces k 2 2 (OMA.S_erdos_558.R k 2 2) := Nat.sInf_mem hne
  by_contra hle
  push Not at hle
  exact OMA.P_erdos_558_R3_H1.not_forces_prime_sq hp hpk
    (OMA.P_erdos_558_R3_H1.forces_mono hle hmem)
