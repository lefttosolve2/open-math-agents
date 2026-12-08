import OMAReductions.R_oeis_a236548_R1
import Mathlib

/-! A236548, indices 101 through 1000.
The prime-rank and gap certificates are adapted from my A233183.R1.H1 proof.
The new witness table is untrusted. Each row is checked against the prime
index, the square totient formula and a factorial gcd test. -/

-- For large candidates, every possible least prime factor of a composite
-- divides one of these small factorials.
private def cutoff (p : ℕ) := if p ≤ 256 then 16 else 140
private def multiple (p : ℕ) := if p ≤ 256 then 20922789888000 else 0x204d6380d6d4a93b8519d1d5228ce52cdfe3d98cbe5256d1f56ccc3c10a9f69879d0a9cd3387c65775f2b66f68d0638135f2a1874487619a7690b7880c2581512669be019413d301cc4a9648728a46307bb948a0000000000000000000000000000000000
private theorem common_eq (p : ℕ) : multiple p = (cutoff p).factorial := by
  by_cases h : p ≤ 256
  · simp only [multiple, cutoff, if_pos h]; decide +kernel
  · simp only [multiple, cutoff, if_neg h]; decide +kernel

private def primeB (p : ℕ) : Bool :=
  if p ≤ 16 then decide p.Prime else decide (p ≤ 19600 ∧ p.gcd (multiple p) = 1)

private theorem primeB_sound {p : ℕ} (h : primeB p = true) : p.Prime := by
  unfold primeB at h
  split at h
  · exact of_decide_eq_true h
  · rename_i big
    obtain ⟨bound, copr⟩ := of_decide_eq_true h
    by_contra hn
    have lim : p ≤ cutoff p ^ 2 := by
      unfold cutoff
      split <;> omega
    have small := (sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp
      ((Nat.minFac_sq_le_self (by omega : 0 < p) hn).trans lim)
    have prime := Nat.minFac_prime (by omega : p ≠ 1)
    have div : p.minFac ∣ multiple p := (common_eq p).symm ▸ Nat.dvd_factorial prime.pos small
    have g := Nat.dvd_gcd (Nat.minFac_dvd p) div
    rw [copr] at g
    exact prime.not_dvd_one g

-- Every word contains sixteen entries, starting at the low end. Lookup
-- arithmetic is used only to read candidates, each of which is then checked.
private def unpack (block : Array (Array ℕ)) (bits i : ℕ) : ℕ :=
  let w := ((block[i/512]?.getD #[])[i/16%32]?).getD 0
  (w >>> (bits*(i%16))) % 2^bits

private def smallPrimes : Array (Array ℕ) := #[
  #[0x1a80bc056029012807c03a017009804401a00b0038014006002, 0x4181fc0e206d035819c0ca06102c814c09e049023810c07a03b, 0x6f834c18e0c506082fc16a0b3056829c14609d04b8254116089, 0x9b84cc24a11b08c845421e10d08384041f60f107783a41ca0e3,
    0xcc864431a1850bf85ec2ea16f0b385842ba15b0a8852c27a139, 0xfb87cc3d61e70ef874c39e1cd0e487043761b70d886bc34a1a3, 0x132897c4b2257128892c48223b11c88cc45a22310e882c4121fd, 0x1678b1457a2b31558a945422951498a3450e28314089dc4d6269,
    0x19d8cdc66a32b1948c746263051808be45ea2ef1738b8c5ba2d7, 0x1d68ea47423971c78e2c6ee3731b88db46be35b1ac8d5468e33d, 0x20c903c8124071fe8fec7ea3f11f28f7c7ae3d11e58f1c7723b3, 0x24592048fe46923191748aa44f224911488643f216909c84a41b,
    0x28193fc9fa4eb270935499e4cd263930497a4b1254928c93a493, 0x2c79604aee5652ae955caa252f294949ca3651728a9444a16509, 0x2f3976cbaa5d12e7972cb925bf2d996b4b565a72cf9664b2a593, 0x3299934c9264732098f4c5e62b311987cc2e611306981cbf65f3,
    0x3699b34d8a6bb35c9ab4d466a134e9a14d0667f33c9994cb6655, 0x3aa9d44e9e74b3a29cdce4e71f3899c24dfa6fb37b9bc4dbe6d9, 0x3e99f3cf9a7c93e19eecf6a79f3ce9e34f167793b99db4ec2757, 0x428a10507e833414a09d04682140aa03d00a7f73f69facfc27db,
    0x46da32d1868bf45ea2b514a89f44da20d0e286942fa1750b2853, 0x4a4a50d26a92f495a49524691d483a4151f28f5477a3a51c28dd, 0x4e3a6b53529a34cda63d3129854bba5c52d695f4aca55529e94d, 0x530a95d492a3d51ca8c5442a1f509a7f53ee9f54f7a7ad3c69d9,
    0x55aaaad552a9f54caa5d526a8b542aa054fea7b53aa9bd4cea63, 0x596aca5646b1b58aac45606af3578abb55ceae556cab3d582abd, 0x5e1aee576eb9b5ccae4d71ab895bdadbd6cab5d5abad4568eb3f, 0x62fb16d882c31617b095822c0b603afed7eabe95f0af7579ebcb,
    0x672b38d98ecbb65cb2d5966c9d64ab245912c8363bb1cd8dac61, 0x6aab53da7ed3d696b4ada42d1f689b43da06d0167db3dd9e2ceb, 0x6eab74db9adc96e3b6f5b6edab6d1b635b16d876c2b605af2d69, 0x72bb92dc76e35717b89dc42e1d70bb825bfedfd6f9b79dbcaddb],
  #[0x76abb45d86eb975bbac5d36e95747ba1dcfae75738b9adcbae59, 0x7a9bd3de9af477a1bcc5e52f2578bbc35e16f0777cbbbdddaedb, 0x7ecbf4dfa2fbb7dabecdf5afa77d1be85f2af7f7b5bd9deb6f59, 0x839c1a60a303f81ec0e6057025810c07e01f0037febfedfdefe9,
    0x878c39e1930c185dc2c615f0a5851c276127091843c2160f7079, 0x8c0c5be2d31638afc56628f14589cc4b624f115885c4161fb0f3, 0x906c7ee3eb1ef8f3c75e3a31c58e1c6ae34f1a58d0c66e31b183, 0x947c9f64f3273938c97e4a7247920c8de46322b914c88e43f21d,
    0x996cc9e63330d983cbf65bf2d1966cb0657f2b995acace55f297, 0x9c9ce467173879c0cdee6db3699b3cd766af34f9a4cd16687337, 0xa17d0868373ff9fccfce7db3eb9efcf667ab3c39ddcebe73f39d, 0xa5ed2de9634a1a4fd26691b475a38d1be8d7459a26d116877433,
    0xaa1d506a7b537a95d4a6a4b51fa8bd446a17505a73d38e9ab4cb, 0xae2d706b775b5acdd65eb2358fac1d5feafb56bab3d596abf549, 0xb27d916c7b639b19d896c37619b0ad84ec1f609b03d7debaf5cd, 0xb6cdb4ed9f6c3b5edad6d5f6a9b4fda5ed27675b37d9b6cd3655,
    0xbbbdd8eebb741b99dc9ee4770fb84dbe6def6edb75db96dc36db, 0xbfadfcefd37e1beadf2ef937bfbdcdecef4b79fbcdde56f1b77b, 0xc3fe1f70ef871c33e15709b849c21e0ef06f835c0ee04f00f7ff, 0xc75e3971bf8d9c6be34718f8c1c5ce2cf15b8a7c4ee26f11f885,
    0xcd1e66732f993cc0e5e72b7951ca4e517267931c8de4571fb8f5, 0xd16e88f443a17d08e8174079fdcf6e76f39f9c7cdae6c73579a9, 0xd58eab7557aa7d49ea2750fa7dd3de9af4d3a51d26e8ff46ba2f, 0xd9decdf663b2fd92ec8f60baffd7debcf5c7ad7d6aeb3f593ab9,
    0xde8ef1777fba7dceee47707b7fdb9edaf6cbb59daaed3f68fb41, 0xe2af13f897c45e1ef0cf85bc2be13f067827c09dfbefbf7b3bd7, 0xe90f46fa13cf9e79f387993cb7e5af297947c99e46f22f903c73, 0xec4f61fafbd7bebaf5c7ad3d63eaef54fa97d41e9ff4e7a6bd23,
    0xf05f81fc03df9efaf787bb7dd7ee2f6dfb67da7ed2f67fb33d95, 0xf56fa87d2be8ff44f9c7cdbe4ff26f927c7be2ff15f897c2fe13, 0x3dbbecbf63fb17d83ebb]]

private def witnesses : Array (Array ℕ) := #[#[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xc40c21c50c51021c0000000, 0xc70c21470c20c60831c3083, 0x1831440c31c71051431c6183, 0x1c40c21c61420c63021822c2, 0x830c41430c818b1471c70c3, 0xc31031c21c80c23420c7083, 0x1880830c41462450c31420c8, 0x18d0c30860c20c70840c20c3, 0x1421431820cd1050830c50c4, 0x1431433442450c40c30c62c2, 0x1030842421432030c2288087, 0x1840c31830831c514618d0c2, 0x1840c22c21030c30c2282186, 0x8508610334f0830c50c2146, 0x1cf2870c31090863820c2183, 0x1820c30840c91460c2183142, 0xc70c70c40c318308320318d, 0xc608424608714318a0c9103, 0x830c31020c71cc1021841c5, 0xc82021080871860ce0c20ca, 0x2460c32461c60c70c5185143, 0xc93851061861cc1030c2102, 0x2421490cc1c31481c2283242, 0x8a0950c30841842430861c2, 0x3830c31821c228918414708a, 0x1041861460840c20c4084182],
  #[0x18e1831090c51830c20cc0cc, 0x3433071020c61021031430c2, 0x931060840c60c30891821c5, 0x1c40c70831430850c70c2243, 0x242182145096086083103182, 0xc508318714b1060c21452c3, 0x1c30c22090860c31825841c5, 0xc32831432420c30860c51c7, 0x2431830c21d10831441090c2, 0xc50c20c71831c20c5249184, 0x30408b1472460ca0830870c6, 0xc724508810c0c60c30c7143, 0x832051071c30c8243105102, 0xc60830c20c4083306083203, 0xc308f0861020c32850c4145, 0x1c40c60c70cd0860c42460c3, 0x10d1831021821080c20c3187, 0x3021831c61470c638d1050c4, 0x1431091c70851c63460840c3, 0xc318f1840c508314708a0c8, 0x1491831060830c3443183642, 0x2022c70c60c4183085282105, 0x2023421821091470c21c2104, 0x891c30c63c20c31891421c4, 0xc61031c30c70cc147103084, 0xcc08c1850cd0c6085184487, 0x1471c21c21030831c60c70c4, 0x1072032881c24870c21871c5, 0x2891430c41421c40c7083087, 0x1861021c72060c61470cb14c, 0x70830c5506183]]

private def gapCodes : Array (Array ℕ) := #[
  #[0x0, 0x2, 0x2, 0x8182, 0x2, 0x8182, 0x2, 0x8182, 0x20608282, 0x2, 0x20a08182, 0x8182, 0x2, 0x8182, 0x20608382, 0x20608282],
  #[0x2, 0x20a08182, 0x8182, 0x2, 0x20e08182, 0x8182, 0x20608282, 0x82820608382, 0x8182, 0x2, 0x8182, 0x2, 0x8182, 0x20a0818216083820608282, 0x8182, 0x20608382],
  #[0x2, 0x206082821608182, 0x2, 0x20a08182, 0x20e08182, 0x8182, 0x20608682, 0x20608282, 0x2, 0x206085820a08182, 0x2, 0x8182, 0x2, 0x858206082820e08182, 0x868206083820a08182, 0x8182],
  #[0x2, 0x8182, 0x20608282, 0x2, 0x206086820a08182, 0x20608582, 0x20608382, 0x20608282, 0x2, 0x20a08182, 0x8182, 0x2, 0x206088820e08182, 0x20a081820e086820608282, 0x8182, 0x2],
  #[0x8182, 0x20e081820a088820608582, 0x20a08182, 0x206083821608182, 0x2, 0x8182, 0x20608282, 0x82820608982, 0x20e08182, 0x21a08182, 0x8182, 0x20608282, 0x82820608882, 0x8182, 0x85820608682, 0x206082820e08182],
  #[0x2, 0x206083820a08182, 0x2, 0x22608182, 0x8182, 0x20608282, 0x82820608582, 0x8182, 0x2, 0x8182, 0x81820a085820608382, 0x82820608682, 0x8182, 0x83820608882, 0x8182, 0x20608282],
  #[0x818216082820608382, 0x2, 0x20e081820a086820608b822208182, 0x20a08182, 0x206083822608182, 0x20608682, 0x20608282, 0x2, 0x20a08182, 0x206085820e08182, 0x20608982, 0x20608282, 0x2, 0x20a08182, 0x21a08182, 0x8182],
  #[0x2, 0x888206082820e08182, 0x206083820a08182, 0x2, 0x8182, 0x20608582, 0x20608282, 0x2, 0x85820608b820a08182, 0x8182, 0x20608382, 0x86820608282, 0x206088820a08182, 0x83820608982, 0x206082822e08182, 0x82820608382],
  #[0x22208182, 0x21608182, 0x8182, 0x83820608282, 0x20a08182, 0x8182, 0x86820608382, 0x8182, 0x20a0818216089820608282, 0x206086820e08182, 0x81820a085820608882, 0x2, 0x206089820a08182, 0x2, 0x8182, 0x2],
  #[0x206082820e08182, 0x22e081820e082820608e82, 0x8182, 0x2, 0x8182, 0x20a081821a085820608282, 0x8182, 0x2, 0x8182, 0x828206088823a081820a089820608382, 0x8182, 0x83820608582, 0x206082821a08182, 0x82820608382, 0x8182, 0x20608b82],
  #[0x20608682, 0x20a081823e083820608282, 0x8182, 0x20608382, 0x20608582, 0x8b820608282, 0x20a08182, 0x898206088820e08182, 0x8182, 0x20608282, 0x2, 0x206086820a08182, 0x2, 0x22208182, 0x206082820e08182, 0x2],
  #[0x206083820a08182, 0x2, 0x21608182, 0x20a081822e0868206082823a08182, 0x8182, 0x2, 0x8182, 0x20608382, 0x20608282, 0x82820608582, 0x22608182, 0x20e08182, 0x20608f820a081820e0888206082821608182, 0x2, 0x206089821a08182, 0x83820608282],
  #[0x206085820a08182, 0x20608382, 0x20608e82, 0x85820608282, 0x838206088820a08182, 0x8182, 0x20608b82, 0x20608282, 0x2, 0x20a08182, 0x8e8206085822208182, 0x206082820e08182, 0x206089823e081820e082820608682, 0x2, 0x8182, 0x20608282],
  #[0x2, 0x20a08182, 0x8182, 0x2, 0x8182, 0x81820a086820608382, 0x2, 0x20a08182, 0x20608b820a081820e08982060828222081821a083820608f821608182, 0x20608e82, 0x20609282, 0x83820608282, 0x216081820e0868206089820a08182, 0x206082822e08182, 0x20e081821a082820608882, 0x8182],
  #[0x2, 0x8182, 0x20608282, 0x82820608582, 0x8182, 0x2, 0x23e08182, 0x868206082820e08182, 0x206083820a08182, 0x2, 0x8182, 0x2, 0x8182, 0x20608282, 0x818216082820608982, 0x81820e092820608882],
  #[0x85820608282, 0x8b820608e820a08182, 0x20e08182, 0x8182, 0x20608282, 0x82820608382, 0x8182, 0x89820608582, 0x8182, 0x20a081824a083820608282, 0x8182, 0x20608382, 0x2, 0x8182, 0x20608282, 0x2],
  #[0x20a08182, 0x20608b820e08182, 0x8282060868222081820a08f820608582, 0x21608182, 0x8182, 0x2, 0x898206083820a081825208b8206082820e08182, 0x8182, 0x2, 0x206082821a08182, 0x818222082820608e82, 0x2, 0x206083821608182, 0x92820608282, 0x20a08182, 0x22208182],
  #[0x20e08182, 0x20a081820e08e8206082825208182, 0x21a08182, 0x8182, 0x2, 0x838206082821608182, 0x206086820a08182, 0x81822208b820608382, 0x8f820608282, 0x8182260838206085820a08182, 0x216081820a088820609582, 0x20a08182, 0x8182, 0x2, 0x8182, 0x2],
  #[0x206082820e08182, 0x81820e082820608f82, 0x20608582, 0x20608b82, 0x206094820a0818222089820608282, 0x2, 0x81820a08e8206083821a08182, 0x2, 0x206085820e081821a0928206089820a08182, 0x20608282, 0x82820608382, 0x21608182, 0x8182, 0x2, 0x8182, 0x83820608282],
  #[0x20a08182, 0x206083825608182, 0x2, 0x206082822608182, 0x20e081822e082820608682, 0x20608e821608182, 0x20608282, 0x81823e082820608982, 0x2, 0x8182, 0x2, 0x206082820e08182, 0x81820e082820608582, 0x2, 0x81820a0858206086823a08182, 0x2],
  #[0x20a08182, 0x8182, 0x2, 0x206083822608182, 0x88820608282, 0x20e08182520868206085820a08182, 0x8f8206086820a081820e0858206082824a08182, 0x8182, 0x20609782, 0x83820608282, 0x81820e08b8206088820a08182, 0x2, 0x8182, 0x86820608282, 0x81823e0838206092820a08182, 0x2],
  #[0x8182, 0x95820608282, 0x20a08182, 0x23a08182, 0x8182, 0x81820a083820608582, 0x2, 0x206088821a081822e0858206083820a08182, 0x20608282, 0x2, 0x20a08182, 0x8182, 0x20608682, 0x22e081820a088820608382, 0x20a08182, 0x8182],
  #[0x2, 0x20e08182, 0x8182, 0x20608282, 0x81823a082820608382, 0x20608982, 0x20609482, 0x20a0818216083820608282, 0x8182, 0x20608382, 0x81820a085820608f82, 0x82820608b82, 0x20e08182, 0x8182, 0x252081821608282060978226081820a086820609282, 0x216081820a0838206086822e08182],
  #[0x206083820a08182, 0x95820608882, 0x8182, 0x20608282, 0x2, 0x20a08182, 0x206082823e081820e0888206085821a08182, 0x81821a082820608e82, 0x2, 0x81820a089820608b820e08182, 0x82820608382, 0x8182, 0x818216092820609582, 0x20a0818226083820608282, 0x206083821608182, 0x2],
  #[0x8182, 0x88820608282, 0x20a08182, 0x20e08182, 0x8182, 0x2, 0x8182, 0x20608282, 0x82820609282, 0x8182, 0x2, 0x21608182, 0x206082820e08182, 0x2, 0x206083820a08182, 0x94820608682],
  #[0x8182, 0x20a081821608f820608282, 0x206097822208182, 0x81820a085820608382, 0x2, 0x20a08182, 0x8182, 0x2, 0x81820a08e820609a820e08182, 0x2260818216082820608382, 0x8182, 0x20608882, 0x83820608282, 0x20a08182, 0x8182, 0x206082821a0818226097820608382],
  #[0x82820609582, 0x206085820e08182, 0x20608682, 0x20608282, 0x82820609482, 0x206092822e08182, 0x81820a083820608e82, 0x21a081820e082820608882, 0x8182, 0x20608582, 0x20608282, 0x2, 0x81820a0948206083823a08182260858206086820a08182, 0x2, 0x20608f820a08182, 0x83820608b82],
  #[0x8182, 0x20a081820e086820608282, 0x8182, 0x85820608882, 0x838206082825608182, 0x20a08182, 0x888206083824a08182, 0x8182, 0x20608282, 0x86820608e820e0818226082820608582, 0x206082821608182, 0x2, 0x81821a08f820609a820a08182, 0x23a081820e082820608b825e081820a083820609582, 0x8182, 0x2],
  #[0x858206082822608182, 0x20a08182, 0x8182, 0x81820e08b820608f82, 0x20608282, 0x82820608682, 0x8182, 0x83820608582, 0x206088820a081820e0948206082826a08182, 0x2, 0x8182, 0x2, 0x838206082821a08182, 0x81820a09282060858226081820e088820608e820a08182, 0x2, 0x20a08182],
  #[0x20e08182, 0x23e08182, 0x8182, 0x20608282, 0x2, 0x868206097820a08182, 0x8182, 0x81820a083820608882, 0x2, 0x206083820a08182, 0x2, 0x81820a088820608f821608182, 0x2, 0x8182520898206095820a08182, 0x20608382, 0x97820608b820a0818216086820608282],
  #[0x81820a0858206089820e08182, 0x82820608382, 0x8182, 0x2, 0x8182, 0x2, 0x206085820a08182760838206082822e08182, 0x86820608382, 0x858206082823e08182, 0x20a08182, 0x206086820e08182, 0x2, 0x8182, 0x20608282, 0x2, 0x20a08182],
  #[0x206085826a08182, 0x2, 0x958206082820e08182, 0x206083820a08182, 0x2, 0x206092822208182, 0x20a081821a09d820608282, 0x22e08182, 0x8182, 0x20608382, 0x89820608282, 0x20a08182, 0x21608182, 0x81820a0868206094820e08182, 0x818226082820608382, 0x2],
  #[0x8182, 0x20e081820a08e820608682, 0x20a08182, 0x8182, 0x85820608382, 0x206082825e08182, 0x82820609e82, 0x20e08182, 0x24a08182, 0x206086820a081821608b8206082822608182, 0x20609a82, 0x2, 0x206082820e08182, 0x222081820e082820608982, 0x8182, 0x20608e82],
  #[0x206085820a081824a086820608282, 0x2, 0x206083825608182, 0x20a081822e085820608282, 0x8182, 0x2, 0x206088820e08182, 0x20a081820e09a820608282, 0x8182, 0x86820608582, 0x20a081825e0838206082822208182, 0x8182, 0x20608382, 0x2, 0x8182, 0x20608282],
  #[0x2, 0x83820608f820a08182, 0x8182, 0x828206088824a081820a09d820608582, 0x206082820e081822e094820608e821608182, 0x81820e082820608682, 0x2, 0x8182, 0x20608982, 0x20608282, 0x2, 0x20a08182, 0x206082821a081820e0858206092823a08182, 0x2, 0x20a08182, 0x81821a0838206088823e08182],
  #[0x20608282, 0x81827a082820608382, 0x2, 0x22208182, 0x838206082821608182, 0x81820e086820608b820a08182, 0x2, 0x8182, 0x20608282, 0x20e0818216082820609482, 0x8182, 0x2, 0x20a08182560858206082822e08182, 0x868206082820e081827609a8206097824a08182, 0x206083820a08182, 0x20608582],
  #[0x2, 0x206082825208182, 0x2, 0x206089820a08182, 0x2, 0x206083823e08182, 0x20608282, 0x2, 0x206088820a08182, 0x2, 0x206085820e08182, 0x20608282, 0x82820608382, 0x20a081823a08382060828226081823e09d8206086821608182, 0x206083827a08182, 0x2],
  #[0x206082825608182, 0x82820608982, 0x20e08182, 0x206088821608182, 0x206094820a081821a08e820608282, 0x20608b82, 0x81820a083820609a82, 0x81820e082820608582, 0x2, 0x22e081820a0858206095822608182, 0x20a08182, 0x8182, 0x20609e82, 0x20608382, 0x206085820a0818222094820608282, 0x2],
  #[0x2060a1820e08182, 0x20a081820e085820608282, 0x21a08182, 0x8182, 0x2, 0x8182, 0x81820e0898206086820a081822e083820608282, 0x2, 0x978206082823a08182, 0x20a08182, 0x81822608b8206088820e08182, 0x86820608282, 0x20a08182, 0x25608182, 0x23e081820a0838206085822208182, 0x8182520858206083820a08182],
  #[0x2, 0x8182, 0x20608282, 0x2, 0x20a08182, 0x27608182, 0x206083821a08182, 0x20608282, 0x818256082820608f82, 0x81824a083820608682, 0x20609a820a081820e088820608282, 0x2, 0x23a08182, 0x8182, 0x206097820a0818216083820608282, 0xa1820608382],
  #[0x838206088820a081821a0898206082821608182, 0x8182, 0x2, 0x8182, 0x20608282, 0x2, 0x888206085820a08182, 0x8182, 0x216081820a083820609e82, 0x256081820a08b8206086824a081823a0978206083820a08182, 0x20608f820a08182, 0x20608582, 0x81820a089820608382, 0x21a081827608282060a182, 0x20e08182, 0x206082822208182],
  #[0x81821a082820608382, 0x2, 0x8182, 0x20608582, 0x83820608282, 0x20a08182, 0x206083821608182, 0x2, 0x8182, 0x20a0818222086820608282, 0x20e08182, 0x22608182, 0x8182, 0x20608282, 0x2, 0x20608e820a08182],
  #[0x2, 0x81820a0838206097821608182, 0x81820e08282060a382, 0x86820608f82, 0x20a08182160928206082827a08182, 0x8182, 0x20608682, 0x81820a085820608382, 0x2, 0x20a08182, 0x22608182, 0x20e08182, 0x81824a09a8206085820a081820e08b8206082825e08182, 0x20608982, 0x20a081821a083820608282, 0x8182],
  #[0x8f820608382, 0x206082828e08182, 0x82820608e82, 0x948206085820e08182, 0x20a081822e0888206082821a08182, 0x8182, 0x2, 0x8182, 0x81820e082820609d823a081820a083820608682, 0x81821608b820608982, 0x20608282, 0x2, 0x8182860858206088820a08182, 0x20608382, 0x20608282, 0x222081821a082820609782],
  #[0x2060a4820e08182, 0x20a081820e089820608282, 0x8182, 0x206089820a08182520838206082823e081822e085820609a82, 0x20608382, 0x20608882, 0x20608282, 0x82820608582, 0x20e08182, 0x8182, 0x2, 0x9e8206082821608182, 0x20a08182, 0x8182, 0x2, 0x21a08182],
  #[0x206083820a081825609a8206082820e08182, 0x20608682, 0x2, 0x8182, 0x20608b820a0818222085820608282, 0x2, 0x8182, 0x81820a092820608382, 0x2, 0x20a08182, 0x8182, 0x20a081820e08f8206082822e081823a083820608582, 0x28608182, 0x22608182, 0x8182, 0x83820608282],
  #[0x206092820a08182, 0x838206094820a081823e0a38206082821a081821608e820608382, 0x81820a0958206086822208182, 0x2, 0x20a08182, 0x8182, 0x2, 0x8182, 0x2, 0x206082820e08182, 0x21a081820e082820609a82, 0x21608182, 0x8182, 0x94820608282, 0x206086820a08182, 0x20608e82],
  #[0x8282060858222081820a09d820608382, 0x8182, 0x2, 0x20e08182, 0x26a081822e08e82060a4820a081820e0868206082821608182, 0x8182, 0x83820608282, 0x206085820a08182, 0x20608382, 0x20609282, 0x85820608282, 0x20a08182, 0x868206089820e08182, 0x8182, 0x20608282, 0x2],
  #[0x20a08182, 0x8182, 0x20608582, 0x2, 0x206082820e08182, 0x2, 0x81828e0958206083820a08182, 0x20608882, 0x8f820609e820a081822e089820608282, 0x8182, 0x81820a088820608382, 0x2160818226082820608682, 0x8182560828206083825e081820a0a1820609d820e08182, 0x20608f82, 0x828206088820e081820a086820609a82, 0x8182],
  #[0x2060828226081821a085820608382, 0x82820609282, 0x20e08182, 0x8182, 0x20608b82, 0x20a08182160a4820608282, 0x21a08182, 0x27608182, 0x206082820e08182, 0x2, 0x206083820a08182, 0x81825208f820608882, 0x8e820608282, 0x206085820a08182, 0x2, 0x206083822208182],
  #[0x85820608282, 0x9e8206097820a08182, 0x20608f820e08182, 0x818216094820608b820a081820e092820608282, 0x2, 0x8182, 0x83820608282, 0x20a08182, 0x8182, 0x86820608382, 0x20a081829e0888206082822e08182, 0x206086820e08182, 0x20608582, 0x20608282, 0x2, 0x20a08182],
  #[0x20609e821608182, 0x81820a083820608982, 0x2, 0x206083820a08182, 0x20609d82, 0x2060a382, 0x20608282, 0x82820608682, 0x22208182, 0x206083821608182, 0x20608282, 0x2, 0x20a08182, 0x22e08182, 0x20e08182, 0x206082821a08182],
  #[0x82820608382, 0x8382060828216081821a0958206089824a08182, 0x20a08182, 0x2060828222081825e0948206083827608182, 0x2, 0x23a081822e0838206085820a08182, 0x8182, 0x85820608282, 0x206086820a08182, 0x206083820a081822208b8206082820e08182860a4820609582, 0x9e820608582, 0x20a081823e0868206082825e08182, 0x8182, 0x2, 0x206083829e08182, 0x20608282],
  #[0x2, 0x20a08182, 0x8182, 0x20608282260818216083820608e82, 0x82820608382, 0x868206088821608182, 0x20a08182260838206082824a08182, 0x81827a0888206083823a08182, 0x20608282, 0x2, 0x83820609d820a08182, 0x21608182, 0x206082825208182, 0x2, 0x206092820a08182, 0x2],
  #[0x22608182, 0x206082820e08182, 0x26a081820e082820608582, 0x8182, 0x81823a08282060958222081820a085820608b82, 0x2, 0x81820a0868206083828608182, 0x2, 0x206085820a08182, 0x2, 0x206086820e08182, 0x898206088820a081820e085820608282, 0x8182, 0x2, 0x8182, 0x83820608282],
  #[0x81820e0868206094820a08182, 0x20608982, 0x20608282, 0x2, 0x838206086820a08182, 0x81820a09e82060a9828e08182, 0x8282060a182, 0x8182, 0x20608f82, 0x20609a8216081820e082820608e821a081820a083820608582, 0x2, 0x206082822208182, 0x2, 0x20a08182, 0x8182, 0x20608982],
  #[0x20608382, 0x8e820608282, 0x20a08182, 0x8182, 0x818256083820609782, 0x20608282, 0x82820608382, 0x8f8206086829e08182, 0x8182, 0x20a0818216083820608282, 0x928206083822e08182, 0x206082821608182, 0x81823e0978206094820e081822608282060a482, 0x20608282, 0x818216082820608682, 0x20608882],
  #[0x2, 0x206083820a081824a0858206082820e08182, 0x88820608b82, 0x20a081828e0a18206082821a08182, 0x206085825608182, 0x20608382, 0x20a081822608b820608282, 0x8182, 0x2, 0x20e08182, 0x206082823e08182, 0x82820608382, 0x21a08182, 0x8182, 0x20608582, 0x20608e8226081820e0858206086820a081826a083820608282],
  #[0x20a081822e092820608282, 0x2060a1820e08182, 0x2, 0x868206082828e08182, 0x206088820a08182, 0x2, 0x81820a0838206094821608182, 0x2, 0x26a081824a0888206083820a08182, 0x8982060a9820a08182160978206082829208182, 0x23e081820a0858206083821a08182, 0x20a08182, 0x8182220838206086825208182, 0x206085820a081820e095820608282, 0x20608e82, 0x2],
  #[0x20a081823e0838206082822208182, 0x8182, 0x20608382, 0x2, 0x206082827608182, 0x82820608682, 0x206085820e08182, 0x2060a482, 0x20608282, 0x82820608882, 0x8182, 0x20608982, 0x2, 0x206082820e08182, 0x2, 0xa18206083820a08182],
  #[0x8182, 0x20608582, 0x20608282, 0x2, 0x8582060a3820a08182, 0x8182, 0x226081820a08b820608382, 0x20e0818222086820608e820a08182, 0x8182, 0x20608282, 0x8582060a7825e081821a082820608382, 0x8182, 0x83820608282, 0x20a08182, 0x8182, 0x95820608382],
  #[0x8182, 0x20a0818216086820608282, 0x20e08182, 0x8182, 0x28e081820a085820609d82, 0x8b820609e820a08182, 0x8182, 0x2, 0x21a081825608f8206083820a08182260888206082820e08182, 0x8182, 0x81821a0a48206092820a081823a085820608282, 0x20608382, 0x20608282, 0x818222082820609482, 0x81825e083820608582, 0x20a081820e08e820608282],
  #[0x22208182, 0x8182, 0x2, 0x8182, 0x20609a820a081821a083820608282]]

private def atRank (i : ℕ) := unpack smallPrimes 13 i
private def witness (n : ℕ) := unpack witnesses 6 n
private def gapCode (i : ℕ) := ((gapCodes[i/16]?.getD #[])[i%16]?).getD 0

-- For each integer strictly between successive listed primes the next
-- seven bits give a nontrivial factor. No prime rank can be skipped.
private def checkGap : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, n, codes =>
    let d := codes % 128
    decide (1 < d ∧ d < n ∧ n % d = 0) && checkGap k (n+1) (codes / 128)

private theorem gap_count {k n code : ℕ} (h : checkGap k n code = true) :
    Nat.count Nat.Prime (n+k) = Nat.count Nat.Prime n := by
  induction k generalizing n code with
  | zero => rfl
  | succ k ih =>
    simp only [checkGap, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨big, small, divides⟩, rest⟩ := h
    have composite : ¬ n.Prime := fun hp => (by omega : code % 128 ≠ 1)
      ((Nat.prime_def_lt.mp hp).2 _ small (Nat.dvd_of_mod_eq_zero divides))
    rw [show n+(k+1) = (n+1)+k by omega, ih rest, Nat.count_succ, if_neg composite, Nat.add_zero]

private def rankStep (i : ℕ) : Bool :=
  let p := atRank i
  let q := atRank (i+1)
  decide (p < q) && primeB p && checkGap (q-(p+1)) (p+1) (gapCode i)

private theorem rankStep_sound {i : ℕ} (h : rankStep i = true) :
    Nat.count Nat.Prime (atRank (i+1)) = Nat.count Nat.Prime (atRank i)+1 := by
  simp only [rankStep, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨le, prime⟩, gap⟩ := h
  have count := gap_count gap
  have index : atRank i + 1 + (atRank (i+1) - (atRank i+1)) = atRank (i+1) := by omega
  rw [index, Nat.count_succ, if_pos (primeB_sound prime)] at count
  exact count


private def phiTable : Array ℕ := #[0, 1, 1, 2, 2, 4, 2, 6, 4, 6, 4, 10, 4, 12, 6, 8, 8, 16, 6, 18, 8, 12, 10, 22, 8, 20, 12, 18, 12, 28, 8, 30]
private def phi (k : ℕ) : ℕ := phiTable[k]?.getD 0

private theorem phi_small : ∀ i : Fin 26, i.val.totient = phi i.val := by
  decide +kernel

private theorem phi_square (k : ℕ) (hk : 0 < k) (h : k ≤ 25) :
    Nat.totient (k ^ 2) = k * phi k := by
  have hp : 0 < ∏ p ∈ k.primeFactors, p :=
    Finset.prod_pos fun p h' => (Nat.prime_of_mem_primeFactors h').pos
  have ht : k.totient = phi k := phi_small ⟨k, by omega⟩
  apply Nat.eq_of_mul_eq_mul_right hp
  have he := Nat.totient_mul_prod_primeFactors (k ^ 2)
  rw [Nat.primeFactors_pow k (by decide : 2 ≠ 0)] at he
  rw [he, ← ht, mul_assoc, Nat.totient_mul_prod_primeFactors, sq, mul_assoc]

private def row (n : ℕ) : Bool :=
  let k := witness n
  let i := n - k ^ 2 - 1
  decide (0 < k ∧ k ^ 2 < n ∧ k ≤ 25 ∧ i < 998) &&
    primeB (atRank i) && primeB (k * phi k + atRank i)

private def run (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, s => test s && run test k (s+1)
private def Window (test : ℕ → Bool) (s k : ℕ) : Prop :=
  ∀ n, s ≤ n → n < s+k → test n = true

private theorem run_sound {test : ℕ → Bool} {k s : ℕ} (h : run test k s = true) : Window test s k := by
  induction k generalizing s with
  | zero => intro n lo hi; omega
  | succ k ih =>
    simp only [run, Bool.and_eq_true] at h
    intro n lo hi
    rcases eq_or_lt_of_le lo with rfl | lt
    · exact h.1
    · exact ih h.2 n (by omega) (by omega)

private theorem joinWindow {test : ℕ → Bool} {s a b : ℕ}
    (left : Window test s a) (right : Window test (s+a) b) : Window test s (a+b) := by
  intro n lo hi
  by_cases h : n < s+a
  · exact left n lo h
  · exact right n (by omega) (by omega)

set_option maxRecDepth 2048 in
private theorem rankStepAt0 : Window rankStep 0 50 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rankStepAt50 : Window rankStep 50 50 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rankStepAt100 : Window rankStep 100 50 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rankStepAt150 : Window rankStep 150 50 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rankStepAt200 : Window rankStep 200 50 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rankStepAt250 : Window rankStep 250 50 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rankStepAt300 : Window rankStep 300 50 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rankStepAt350 : Window rankStep 350 50 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rankStepAt400 : Window rankStep 400 50 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rankStepAt450 : Window rankStep 450 50 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rankStepAt500 : Window rankStep 500 50 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rankStepAt550 : Window rankStep 550 50 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rankStepAt600 : Window rankStep 600 50 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rankStepAt650 : Window rankStep 650 50 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rankStepAt700 : Window rankStep 700 50 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rankStepAt750 : Window rankStep 750 50 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rankStepAt800 : Window rankStep 800 50 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rankStepAt850 : Window rankStep 850 50 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rankStepAt900 : Window rankStep 900 50 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rankStepAt950 : Window rankStep 950 47 := run_sound (by decide +kernel)

private theorem rankStepRange0To100 : Window rankStep 0 100 :=
  joinWindow rankStepAt0 rankStepAt50

private theorem rankStepRange100To200 : Window rankStep 100 100 :=
  joinWindow rankStepAt100 rankStepAt150

private theorem rankStepRange200To300 : Window rankStep 200 100 :=
  joinWindow rankStepAt200 rankStepAt250

private theorem rankStepRange300To400 : Window rankStep 300 100 :=
  joinWindow rankStepAt300 rankStepAt350

private theorem rankStepRange400To500 : Window rankStep 400 100 :=
  joinWindow rankStepAt400 rankStepAt450

private theorem rankStepRange500To600 : Window rankStep 500 100 :=
  joinWindow rankStepAt500 rankStepAt550

private theorem rankStepRange600To700 : Window rankStep 600 100 :=
  joinWindow rankStepAt600 rankStepAt650

private theorem rankStepRange700To800 : Window rankStep 700 100 :=
  joinWindow rankStepAt700 rankStepAt750

private theorem rankStepRange800To900 : Window rankStep 800 100 :=
  joinWindow rankStepAt800 rankStepAt850

private theorem rankStepRange900To997 : Window rankStep 900 97 :=
  joinWindow rankStepAt900 rankStepAt950

private theorem rankStepRange0To200 : Window rankStep 0 200 :=
  joinWindow rankStepRange0To100 rankStepRange100To200

private theorem rankStepRange200To400 : Window rankStep 200 200 :=
  joinWindow rankStepRange200To300 rankStepRange300To400

private theorem rankStepRange400To600 : Window rankStep 400 200 :=
  joinWindow rankStepRange400To500 rankStepRange500To600

private theorem rankStepRange600To800 : Window rankStep 600 200 :=
  joinWindow rankStepRange600To700 rankStepRange700To800

private theorem rankStepRange800To997 : Window rankStep 800 197 :=
  joinWindow rankStepRange800To900 rankStepRange900To997

private theorem rankStepRange0To400 : Window rankStep 0 400 :=
  joinWindow rankStepRange0To200 rankStepRange200To400

private theorem rankStepRange400To800 : Window rankStep 400 400 :=
  joinWindow rankStepRange400To600 rankStepRange600To800

private theorem rankStepRange0To800 : Window rankStep 0 800 :=
  joinWindow rankStepRange0To400 rankStepRange400To800

private theorem rankStepRange0To997 : Window rankStep 0 997 :=
  joinWindow rankStepRange0To800 rankStepRange800To997

private theorem allRanks : Window rankStep 0 997 := rankStepRange0To997

set_option maxRecDepth 2048 in
private theorem rows101 : Window row 101 28 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rows129 : Window row 129 28 := run_sound (by decide +kernel)

private theorem rows101to157 : Window row 101 56 := joinWindow rows101 rows129

set_option maxRecDepth 2048 in
private theorem rows157 : Window row 157 28 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rows185 : Window row 185 28 := run_sound (by decide +kernel)

private theorem rows157to213 : Window row 157 56 := joinWindow rows157 rows185

private theorem rows101to213 : Window row 101 112 := joinWindow rows101to157 rows157to213

set_option maxRecDepth 2048 in
private theorem rows213 : Window row 213 28 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rows241 : Window row 241 28 := run_sound (by decide +kernel)

private theorem rows213to269 : Window row 213 56 := joinWindow rows213 rows241

set_option maxRecDepth 2048 in
private theorem rows269 : Window row 269 28 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rows297 : Window row 297 29 := run_sound (by decide +kernel)

private theorem rows269to326 : Window row 269 57 := joinWindow rows269 rows297

private theorem rows213to326 : Window row 213 113 := joinWindow rows213to269 rows269to326

private theorem rows101to326 : Window row 101 225 := joinWindow rows101to213 rows213to326

set_option maxRecDepth 2048 in
private theorem rows326 : Window row 326 28 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rows354 : Window row 354 28 := run_sound (by decide +kernel)

private theorem rows326to382 : Window row 326 56 := joinWindow rows326 rows354

set_option maxRecDepth 2048 in
private theorem rows382 : Window row 382 28 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rows410 : Window row 410 28 := run_sound (by decide +kernel)

private theorem rows382to438 : Window row 382 56 := joinWindow rows382 rows410

private theorem rows326to438 : Window row 326 112 := joinWindow rows326to382 rows382to438

set_option maxRecDepth 2048 in
private theorem rows438 : Window row 438 28 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rows466 : Window row 466 28 := run_sound (by decide +kernel)

private theorem rows438to494 : Window row 438 56 := joinWindow rows438 rows466

set_option maxRecDepth 2048 in
private theorem rows494 : Window row 494 28 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rows522 : Window row 522 29 := run_sound (by decide +kernel)

private theorem rows494to551 : Window row 494 57 := joinWindow rows494 rows522

private theorem rows438to551 : Window row 438 113 := joinWindow rows438to494 rows494to551

private theorem rows326to551 : Window row 326 225 := joinWindow rows326to438 rows438to551

private theorem rows101to551 : Window row 101 450 := joinWindow rows101to326 rows326to551

set_option maxRecDepth 2048 in
private theorem rows551 : Window row 551 28 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rows579 : Window row 579 28 := run_sound (by decide +kernel)

private theorem rows551to607 : Window row 551 56 := joinWindow rows551 rows579

set_option maxRecDepth 2048 in
private theorem rows607 : Window row 607 28 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rows635 : Window row 635 28 := run_sound (by decide +kernel)

private theorem rows607to663 : Window row 607 56 := joinWindow rows607 rows635

private theorem rows551to663 : Window row 551 112 := joinWindow rows551to607 rows607to663

set_option maxRecDepth 2048 in
private theorem rows663 : Window row 663 28 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rows691 : Window row 691 28 := run_sound (by decide +kernel)

private theorem rows663to719 : Window row 663 56 := joinWindow rows663 rows691

set_option maxRecDepth 2048 in
private theorem rows719 : Window row 719 28 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rows747 : Window row 747 29 := run_sound (by decide +kernel)

private theorem rows719to776 : Window row 719 57 := joinWindow rows719 rows747

private theorem rows663to776 : Window row 663 113 := joinWindow rows663to719 rows719to776

private theorem rows551to776 : Window row 551 225 := joinWindow rows551to663 rows663to776

set_option maxRecDepth 2048 in
private theorem rows776 : Window row 776 28 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rows804 : Window row 804 28 := run_sound (by decide +kernel)

private theorem rows776to832 : Window row 776 56 := joinWindow rows776 rows804

set_option maxRecDepth 2048 in
private theorem rows832 : Window row 832 28 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rows860 : Window row 860 28 := run_sound (by decide +kernel)

private theorem rows832to888 : Window row 832 56 := joinWindow rows832 rows860

private theorem rows776to888 : Window row 776 112 := joinWindow rows776to832 rows832to888

set_option maxRecDepth 2048 in
private theorem rows888 : Window row 888 28 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rows916 : Window row 916 28 := run_sound (by decide +kernel)

private theorem rows888to944 : Window row 888 56 := joinWindow rows888 rows916

set_option maxRecDepth 2048 in
private theorem rows944 : Window row 944 28 := run_sound (by decide +kernel)

set_option maxRecDepth 2048 in
private theorem rows972 : Window row 972 29 := run_sound (by decide +kernel)

private theorem rows944to1001 : Window row 944 57 := joinWindow rows944 rows972

private theorem rows888to1001 : Window row 888 113 := joinWindow rows888to944 rows944to1001

private theorem rows776to1001 : Window row 776 225 := joinWindow rows776to888 rows888to1001

private theorem rows551to1001 : Window row 551 450 := joinWindow rows551to776 rows776to1001

private theorem rows101to1001 : Window row 101 900 := joinWindow rows101to551 rows551to1001

private theorem rank_count {i : ℕ} (hi : i < 998) : Nat.count Nat.Prime (atRank i) = i := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    rw [rankStep_sound (allRanks i (Nat.zero_le _) (by omega)), ih (by omega)]

theorem OMA.solution : OMA.R_oeis_a236548_R1.H1 := by
  intro n lo hi
  have ok := rows101to1001 n lo (by omega)
  simp only [row, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨pos, small, bound, rank⟩, prime⟩, sum⟩ := ok
  have hp := Nat.nth_count (primeB_sound prime)
  let k := witness n
  let i := n - k ^ 2 - 1
  change Nat.nth Nat.Prime (Nat.count Nat.Prime (atRank i)) = atRank i at hp
  rw [rank_count rank] at hp
  unfold OMA.S_oeis_a236548.a
  apply (Set.ncard_pos (Set.Finite.subset (Set.finite_Iio n) ?_)).mpr
  · refine ⟨k, pos, small, ?_⟩
    change (Nat.totient (k ^ 2) + Nat.nth Nat.Prime i).Prime
    rw [hp, phi_square k pos bound]
    exact primeB_sound sum
  · intro j hj
    exact lt_of_le_of_lt (Nat.le_self_pow (by decide : 2 ≠ 0) j) hj.2.1
