import OMAReductions.R_oeis_a375204_R2

-- Credit: @billylubanski
-- Short coordinates for all admissible n > 753 would suffice, without
-- inspecting the prime factors of the least coordinate. Descent by a
-- square reduces this stronger assertion to squarefree inputs and thirteen
-- fixed families of prime-square multiples. Both steps are expressed by
-- the two-squares criterion, with no minimization.
namespace OMA.R_oeis_a375204_R2_H2_R1

open OMA.S_oeis_a375204

def H1 : Prop :=
  ∀ n : ℕ, 753 < n → Squarefree n → n % 8 ≠ 7 →
    ∃ x : ℕ, 12 * x^2 ≤ n ∧
      ∀ q ∈ (n - x^2).primeFactors, q % 4 = 3 → Even (padicValNat q (n - x^2))

def H2 : Prop :=
  ∀ d ∈ ({3, 6, 11, 22, 43, 67, 70, 133, 142, 267, 427, 438, 753} : Finset ℕ),
    ∀ p : ℕ, p.Prime → 2 < p → 753 < p * p * d →
      ∃ x : ℕ, 12 * x^2 ≤ p * p * d ∧
        ∀ q ∈ (p * p * d - x^2).primeFactors, q % 4 = 3 →
          Even (padicValNat q (p * p * d - x^2))

lemma fromSieve {n : ℕ} (h : ∃ x : ℕ, 12 * x^2 ≤ n ∧
    ∀ q ∈ (n - x^2).primeFactors, q % 4 = 3 → Even (padicValNat q (n - x^2))) :
    ∃ x y z : ℕ, n = x^2 + y^2 + z^2 ∧ 12 * x^2 ≤ n := by
  obtain ⟨x, hx, hf⟩ := h
  obtain ⟨y,z,h⟩ := Nat.eq_sq_add_sq_iff.mpr hf
  exact ⟨x,y,z, by omega, hx⟩

-- A 13-bit field for each input, with x in three bits, followed by
-- five bits each for y and z. All 458 required witnesses are checked.
set_option maxHeartbeats 3000000 in
lemma small (d : ℕ) (hd : d ≤ 753) (h4 : ¬ 4 ∣ d) (h8 : d % 8 ≠ 7)
    (hbad : d ∉ ({3, 6, 11, 22, 43, 67, 70, 133, 142, 267, 427, 438, 753} : Finset ℕ)) :
    ∃ x y z : ℕ, d = x^2 + y^2 + z^2 ∧ 12 * x^2 ≤ d := by
  let tab : ℕ := 0x656b644000cace5636400000006c6b482000d8cec636240000006c47620000d84ec2360000000068e74700009ccce630c200000059ef458000ca5ddb346200000059e6cf0000ca4e52345400000068a7450000bb4dda30b0000000686f442000abee5072800000006867430000c9ddd8f4220000006827410000c9ce4e2ec000000055eacd8000abcd5e326400000064c7260000c95e12709000000059a6cd0000c94e4a252200000055cf244000c8de48724000000055c6ae0000c8ce4632240000006447220000c84e4232000000004a2e704000ba5ce067000000004a26510000ba4dd22cb40000005966cb0000b9ee0a7050000000557a8e20009bddd06e800000004deb0340009bccde30300000005ceb022000b9cdce30100000005cce8d4000aadd1a68d00000005cc6e60000aacd5626e40000004dc66e0000b94dca24f400000049e64f0000b8ddc86e400000005546aa0000b8cdc62e240000005c46e20000b84dc22e00000000552a8b4000aa4d5228b000000045ea89c0008bcc5e210200000058a6c500009aed506a80000000586ec42000a9dcd72c340000005866c30000a9cd4e2c220000005826c100009accd6289000000054c6a60000a95c5b288600000054aa4c2000a94d4a28820000004d466a00008b4c5a2a40000000546a0e2000a8cd4628700000005446a20000a84d422a00000000000286200099ec5862c00000003dce85400000050a68500000003dc5ee000099dd06e8420000004cea83400099ccce283000000049264900007b5d0268100000004cc66600007b4bda1ce200000045462a0000994cca1ec800000048ee64400098dcc8664000000048e647000098ccc61ec00000004c46620000984cc2260000000048ae0a20007adc50628000000048a64500007acbd6208a00000044ea44200089cc4e209000000048664300007a6c4b24220000004826410000895b58e0820000003965cb0000894c4a1ac00000003d2a2440007a4bd22240000000446a06600088cc461ca20000004446220000884c422200000000392e05400079dc0a60500000003925c9000079cbce20420000003545aa000000040660300000003cc5e60000795c0260100000003ca98a6000794bca1c7400000038e5c700005acad61e400000003c69a8400078cbc61a800000003c45e20000784bc21e0000000038a5c5000069cb4e1886000000386dc420005a5b4b18820000003865c300005a4ad21c220000003825c10000694b4a1870000000292da4400068db485a40000000292549000068cb461a240000003445a20000684b421a0000000025294820004a4a5218420000002cc5660000595b06583000000028e5470000594aca1810000000000164400058dac856400000002c6800000058cac610820000002c45620000584ac2160000000024c5260000495a0e50700000002865430000494a4a1422000000282541000039c9ce1240000000246905400048ca4610500000002445220000484a4212000000001ca90340003949ca10300000000001022000000202501000000018a4c5000038c9c60e240000001c44e200003849c20e000000001864c300000001484a400000001824c1000028c94608420000001444a200002849420a00000000000082200018c8c608100000000c446200000000c2060000000000004100000000420200000
  let x := fun i => (tab >>> (13 * i)) % 8
  let y := fun i => (tab >>> (13 * i + 3)) % 32
  let z := fun i => (tab >>> (13 * i + 8)) % 32
  have chk : ∀ i : Fin 754, ¬ 4 ∣ i.val → i.val % 8 ≠ 7 → i.val ∉ ({3, 6, 11, 22, 43, 67, 70, 133, 142, 267, 427, 438, 753} : Finset ℕ) →
      i.val = (x i.val)^2 + (y i.val)^2 + (z i.val)^2 ∧ 12 * (x i.val)^2 ≤ i.val := by
    decide +kernel
  exact ⟨x d, y d, z d, chk ⟨d, by omega⟩ h4 h8 hbad⟩

lemma oddSquare (p : ℕ) (ho : Odd p) : p*p % 8 = 1 := by
  have h2 := Nat.odd_iff.mp ho
  have hm : p%8%2 = p%2 := Nat.mod_mod_of_dvd _ (by decide)
  rw [Nat.mul_mod]
  have he : p%8 = 1 ∨ p%8 = 3 ∨ p%8 = 5 ∨ p%8 = 7 := by omega
  rcases he with h|h|h|h <;> rw [h]

lemma short (hs : H1) (hl : H2) (n : ℕ) (hn : 753 < n) (h4 : ¬ 4 ∣ n) (h8 : n%8 ≠ 7) :
    ∃ x y z : ℕ, n = x^2 + y^2 + z^2 ∧ 12 * x^2 ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases sf : Squarefree n
    · exact fromSieve (hs n hn sf h8)
    rw [Nat.squarefree_iff_prime_squarefree] at sf
    push Not at sf
    obtain ⟨p, hp, d, rfl⟩ := sf
    have h2 : 2 < p := by
      have h := hp.two_le
      by_contra! hle
      have eq : p = 2 := by omega
      subst p
      exact h4 (dvd_mul_right _ _)
    have hd4 : ¬ 4 ∣ d := fun h => h4 (dvd_mul_of_dvd_right h _)
    have hd8 : d%8 ≠ 7 := by
      rw [Nat.mul_mod, oddSquare p (hp.odd_of_ne_two h2.ne'), one_mul, Nat.mod_mod] at h8
      exact h8
    have hdpos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    have hdlt : d < p*p*d := by
      have : 1 < p*p := by nlinarith
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right this hdpos
    by_cases hb : d ∈ ({3, 6, 11, 22, 43, 67, 70, 133, 142, 267, 427, 438, 753} : Finset ℕ)
    · exact fromSieve (hl d hb p hp h2 hn)
    have hd : ∃ x y z : ℕ, d = x^2+y^2+z^2 ∧ 12*x^2 ≤ d := by
      rcases le_or_gt d 753 with h | h
      · exact small d h hd4 hd8 hb
      · exact ih d hdlt h hd4 hd8
    obtain ⟨x,y,z,hxyz,hx⟩ := hd
    refine ⟨p*x,p*y,p*z, ?_, ?_⟩
    · rw [hxyz]; ring
    · calc 12 * (p*x)^2 = p*p*(12*x^2) := by ring
           _ ≤ p*p*d := Nat.mul_le_mul_left _ hx

lemma sqResidue (x : ℤ) : x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4 := by
  rw [pow_two, Int.mul_emod]
  have hu := Int.emod_lt_of_pos x (show (0:ℤ) < 8 by decide)
  have hl := Int.emod_nonneg x (show (8:ℤ) ≠ 0 by decide)
  interval_cases x%8 <;> decide

theorem main : H1 → H2 → OMA.R_oeis_a375204_R2.H2 := by
  intro hs hl n p hn h4 _ _ _
  classical
  unfold a
  split
  · rename_i hex
    have herr := hex
    obtain ⟨v,w,u,h⟩ := herr
    have h8 : n%8 ≠ 7 := by
      have hr := congrArg (fun z : ℤ => z % 8) h
      change (n : ℤ) % 8 = ((v : ℤ)^2 + w^2 + u^2) % 8 at hr
      rw [Int.add_emod, Int.add_emod ((v:ℤ)^2)] at hr
      have hv := sqResidue (v : ℤ)
      have hw := sqResidue w
      have hu := sqResidue u
      omega
    obtain ⟨x,y,z,he,hx⟩ := short hs hl n hn h4 h8
    have hrep : ∃ s t : ℤ, (n : ℤ) = (x : ℤ)^2+s^2+t^2 :=
      ⟨y,z,by exact_mod_cast he⟩
    have hmin := Nat.find_min' hex hrep
    rw [Int.toNat_natCast]
    exact le_trans (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left hmin 2)) hx
  · simp

end OMA.R_oeis_a375204_R2_H2_R1

