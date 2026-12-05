import OMAReductions.R_mo_282159_R1

-- Reduction mo-282159.R1.H2.R1 of step mo-282159.R1.H2
-- Credit: @para1lel

namespace OMA.R_mo_282159_R1_H2_R1

/-- The first six binary digits are forced, uniformly in the offset and the index. -/
def H1 : Prop := ∀ (d N e : ℕ) (w : ℕ → ℕ), e ≤ 6 → 0 < N → 2^e ∣ N →
  (∀ i, 0 < i → i < N → i*w (i+1) = w i*(w i+i+d)) → 2^e ∣ w N*(w N+d)

/-- At each higher level this is a finite graph reachability question. The states,
indices and offset are bounded and all transitions are congruences. It is enough to
exclude the single nonzero residue whose lower bits vanish. -/
def H2 : Prop := ∀ e : ℕ, 6 ≤ e → let m := 2^(e+1)
  ∀ d : Fin m, ∀ x : Fin (m+1) → Fin m,
    (∀ i : Fin m, 0 < i.val → i.val * (x i.succ).val ≡
      (x i.castSucc).val * ((x i.castSucc).val + i.val + d.val) [MOD m]) →
    (x (Fin.last m)).val * ((x (Fin.last m)).val + d.val) % m ≠ 2^e

theorem main : H1 → H2 → OMA.R_mo_282159_R1.H2 := by
  intro hbase hstep d w N e _ hN hr _ hdvd
  induction e with
  | zero => simp
  | succ e ih =>
    by_cases hsmall : e+1 ≤ 6
    · exact hbase d N (e+1) w hsmall hN hdvd hr
    let m := 2^(e+1)
    have hm : 0 < m := pow_pos (by decide) _
    obtain ⟨q,hq⟩ := hdvd
    have hqpos : 0 < q := by
      apply Nat.pos_of_ne_zero
      intro hz
      rw [hz,Nat.mul_zero] at hq
      omega
    let b := (q-1)*m
    have hNb : N = b+m := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hqpos.ne'
      change N = (t.succ-1)*2^(e+1)+2^(e+1)
      rw [hq,Nat.mul_succ,Nat.succ_sub_one,mul_comm (2^(e+1)) t]
    let x (j : Fin (m+1)) : Fin m := ⟨w (b+j.val)%m,Nat.mod_lt _ hm⟩
    let a : Fin m := ⟨d%m,Nat.mod_lt _ hm⟩
    have hb0 : b ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
    have ha := Nat.mod_modEq d m
    have hx (i : Fin m) (hi : 0 < i.val) : i.val * (x i.succ).val ≡
        (x i.castSucc).val * ((x i.castSucc).val + i.val + a.val) [MOD m] := by
      have hi' : b+i.val ≡ i.val [MOD m] := by simpa using hb0.add_right i.val
      have he := hr (b+i.val) (by omega) (by have := i.isLt; omega)
      let u := w (b+i.val)
      let v := w (b+i.val+1)
      have hu := Nat.mod_modEq u m
      have hv := Nat.mod_modEq v m
      change i.val*(v%m) ≡ (u%m)*(u%m+i.val+d%m) [MOD m]
      have hcong : (b+i.val)*v ≡ u*(u+(b+i.val)+d) [MOD m] := congrArg (fun z => z % m) he
      exact ((hi'.symm.mul hv).trans hcong).trans (hu.symm.mul ((hu.symm.add hi').add ha.symm))
    have hforbid := hstep e (by omega) a x hx
    have hterm : (x (Fin.last m)).val = w N % m := by simp [x,hNb]
    have he : w N*(w N+d) ≡ (x (Fin.last m)).val*((x (Fin.last m)).val+a.val) [MOD m] := by
      rw [hterm]; exact (Nat.mod_modEq (w N) m).symm.mul ((Nat.mod_modEq (w N) m).symm.add ha.symm)
    have hne : w N*(w N+d)%m ≠ 2^e := fun hh => hforbid (Eq.trans (Eq.symm he) hh)
    have hdiv : 2^e ∣ N := (pow_dvd_pow 2 (Nat.le_succ e)).trans ⟨q,hq⟩
    obtain ⟨t,ht⟩ := ih hdiv
    by_cases ht' : 2 ∣ t
    · obtain ⟨j,hj⟩ := ht'; exact ⟨j,by rw [ht,hj,pow_succ,Nat.mul_assoc]⟩
    · exfalso; apply hne; rw [ht]; change (2^e*t)%(2^e*2) = 2^e
      rw [Nat.mul_mod_mul_left]; have : t%2=1 := by omega
      rw [this,Nat.mul_one]

end OMA.R_mo_282159_R1_H2_R1
