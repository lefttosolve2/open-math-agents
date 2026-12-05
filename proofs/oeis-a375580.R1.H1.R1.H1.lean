import OMAReductions.R_oeis_a375580_R1_H1_R1
import Mathlib

namespace OeisA375580R1H1R1H1
private def maskB : ℕ := 585619824295159980
private def primB : ℕ := 1922760350154212639070

private def isPrime_small (n : ℕ) : Bool :=
  if n ≤ 59 then Nat.testBit maskB n else (Nat.gcd n primB == 1)

private lemma isPrime_small_le : (List.range 60).all (fun n => isPrime_small n == decide n.Prime) = true := by
  decide +kernel

private lemma primB_eq : primB = ∏ p ∈ (Finset.range 60).filter Nat.Prime, p := by
  decide +kernel

private lemma primB_dvd_of_prime (p : ℕ) (hp : p.Prime) (hle : p ≤ 59) : p ∣ primB := by
  rw [primB_eq]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)

private lemma isPrime_small_iff (n : ℕ) (hn : n ≤ 3720) : isPrime_small n = true ↔ n.Prime := by
  by_cases hle : n ≤ 59
  · have h := List.all_eq_true.mp isPrime_small_le n (List.mem_range.mpr (by omega))
    simp only [beq_iff_eq] at h
    rw [h, decide_eq_true_eq]
  · simp only [isPrime_small, hle, ↓reduceIte, beq_iff_eq]
    constructor
    · intro hgcd
      by_contra hnp
      have hne1 : n ≠ 1 := by omega
      have hmp : n.minFac.Prime := Nat.minFac_prime hne1
      have hmd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hmle : n.minFac ≤ 59 := by
        by_contra hgt
        have hnext : 61 ≤ n.minFac := by
          have hgap : (List.range 1).all (fun k => !decide (60 + k).Prime) = true := by decide +kernel
          by_contra hlt
          have hk := List.all_eq_true.mp hgap (n.minFac - 60) (List.mem_range.mpr (by omega))
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hk
          rw [show 60 + (n.minFac - 60) = n.minFac by omega] at hk
          exact hk hmp
        nlinarith
      have hdp : n.minFac ∣ primB := primB_dvd_of_prime _ hmp hmle
      have hdg : n.minFac ∣ Nat.gcd n primB := Nat.dvd_gcd hmd hdp
      rw [hgcd] at hdg
      exact hmp.ne_one (Nat.eq_one_of_dvd_one hdg)
    · intro hp
      rw [primB_eq]
      exact Nat.Coprime.prod_right fun q hq => by
        have hq' := Finset.mem_filter.mp hq
        have hql : q < 60 := Finset.mem_range.mp hq'.1
        exact (Nat.coprime_primes hp hq'.2).mpr (by omega)


private def wArr : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 167903240, 0, 0, 167903237, 50337794, 251822092, 0, 0, 251822089, 0, 0, 302252041, 0, 314828809, 0, 251756553, 0, 0, 0, 176289794, 251805701, 528683044, 0, 0, 276897803, 554256400, 167804933, 0, 0, 0, 0, 252477441, 0, 0, 302487554, 0, 822786080, 0, 352780291, 0, 0, 504496133, 0, 251699209, 0, 377589772, 315852801, 0, 0, 276897798, 0, 0, 0, 0, 251760643, 0, 0, 0, 0, 167788549, 352450566, 0, 0, 831959051, 504238083, 0, 0, 0, 0, 0, 873463821, 646324235, 0, 831467531, 957351952, 503709701, 0, 0, 201363459, 0, 0, 192985090, 0, 0, 218120200, 554256388, 0, 0, 100669442, 529643522, 784926731, 985917487, 0, 0, 0, 453574658, 0, 0, 503611397, 0, 0, 213944323, 0, 0, 276879364, 0, 1411645461, 0, 518166529, 0, 377763842, 1762836536, 0, 705167367, 0, 1108869131, 0, 0]

private lemma okAll : (List.range 126).all (fun q =>
    let p := 24 * q + 5
    if p ≤ 176 || 3000 < p || !isPrime_small p then true
    else
      let v := wArr[q]!
      let x := v % 2048
      let y := (v >>> 11) % 2048
      let k := v >>> 22
      decide (1 ≤ x) && decide (x ≤ p / 3) &&
      decide (x ≤ y) && decide (y ≤ (p - x) / 2) &&
      decide (k ≤ p) && decide (x * y * (p - x - y) = k ^ 3)) = true := by decide +kernel

end OeisA375580R1H1R1H1

theorem OMA.solution : OMA.R_oeis_a375580_R1_H1_R1.H1 := by
  intro p hle hp hgt hmod _
  set q := p / 24
  have hpq : 24 * q + 5 = p := by omega
  have h := List.all_eq_true.mp OeisA375580R1H1R1H1.okAll q (List.mem_range.mpr (by omega))
  dsimp only at h
  rw [hpq] at h
  have hps : OeisA375580R1H1R1H1.isPrime_small p = true := (OeisA375580R1H1R1H1.isPrime_small_iff p (by omega)).mpr hp
  have h1 : decide (p ≤ 176) = false := decide_eq_false (by omega)
  have h2 : decide (3000 < p) = false := decide_eq_false (by omega)
  simp only [hps, h1, h2, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hx1, hxp⟩, hxy⟩, hyp⟩, hkp⟩, hcube⟩
  set v := OeisA375580R1H1R1H1.wArr[q]!
  set x := v % 2048
  set y := (v >>> 11) % 2048
  set k := v >>> 22
  unfold OMA.S_oeis_a375580.a
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨x, Finset.mem_Icc.mpr ⟨hx1, hxp⟩, ?_⟩
  exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hxy, hyp⟩, k, hkp, hcube⟩⟩
