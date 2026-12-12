import OMAStatements.S_oeis_a338489

-- Reduction oeis-a338489.R2 of A338489: Let t be the closest triangular number to n! (in case n=2, the only case where we have a tie, take the larger t); then a(n) = n! -
-- Credit: @dysfunctionalsapien
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a338489_R2


-- A short list of bit masks of quadratic residues. The checker verifies both
-- that each mask contains every square class and that one mask excludes
-- the tested value at each index. No primality assumptions are needed.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private lemma sieve (n : ℕ) (hl : 6 ≤ n) (hu : n ≤ 4096) :
    ¬ IsSquare (8*n.factorial+1) := by
  let masks : List (ℕ × ℕ) := [
    (4283, 0x26972881f36f2ab810a48615f776343eb9be678a2b86ecd941c0c1c6a18be5176168751796d16f37e7602ad3120e4d788afc0faf4fa85b8726ed2e604298bc8083f9923b8099ecc479861dfc8610b094069497ebe7364ce4b8f6fb038f0dc53e7b36445bbe4137458e04673e8c712a95f2975719e643d7ee9ab73c7a241a2bba7bb1507d68e6a1602bea383d561b5adbc43c6b92ed08401f2e82adbe70bb3ccebac339de2c8117644395b1928b0e468f203a00831520aba57a11ea495a8db0138434a596ce9f88606147ceaca090db897e56bf8f82d1b5137a5ad5adb7322dc955b679918891f92d56828ae0188453532c3731c0f50ac077b6dbbc67b6216466d52035a999ff9108836e039363f893eef7600666a53fb5499d97b9219c2249211fcaf50fc7313cb3535dee7f8aebe954b6076ee766192556c4bb3124a54a5a1375274be0e0295816e24f6faca8c1d79f9ee068c965ad3de37f24ea56da877a15a2afb573effa3fb0e9d8f2eb672563dd9177ecb84633ca28cc322f1824abe8b07fdef48b629c3dc24a5279543e3a82bf97a98e941f57221a22ba7dba1c312a688143d98671516b056ab71ce8319df8e5d137d8225dd9321835c4f0e3f2090e2d8cd93182816d69fd6f2f79ec0479e61dcc866fe23b6603efec2e6bdf98b489b1e25ea0d0a0fc0aee14d8fb734abf918130974961751e97917582e7a9c7cfc7d64c89e2bae19826283d39110579edaf7e2ab09307eeb169b),
    (4139, 0x23b4348ff59b2f5140c92925b741cda8caee4b39f639f6dd34808bbc1a1c623e4e6713478b71b53c1496b12904870809b09a6aba3f30341abc67ec1f92e7e042da1796d1a8b0cfd42e71d0e924c9a40ebd8e799361eca22cefca3f94eb2eff3835bf387387672076a411b1bfa19eec73645ec6d5174ee95028f753c443fa8ae20d22b8d42d9719e8233e64aa0a01088fa752c1ed4cab163cb38a4e6823dfef4774486a43802d78a1c7fd431f23a7f60f02445f77e054299a1764f3020015a06bb1c83040e56fc0e57bd5d6d5a3aa91c372cbb8bd25b8750166ad3912524ed1f482db8c474b975898b8848a03122999bae36b558589a01bde9ea544367b2246f2bf19a3a6702b09dbb2193dd5a868427fa6e5e552938a2666bb73faedee2e6e5162d1dce24bed0748db5b7634a997f51e25b42e22cb13c76aa3a5494542158fc0958fdf3ec7229fa57ffbf30d917a66bd5f81105ddbf0f901a3b073d401c7ae14bfe3da9edd11d08043be98dae32c3972acd487cb51a0eef7fafaad9833be867164bd4e2bb4fb8aea03ddc3510ebf5688d17549c85d931c8867a027277da91fb191e31e30253e3008b28d603ac08cbbac87936618e428fda6cdb68f4718bd40cf2ea749617a4bdf818b607c819c2a7d3f303a2a9a6f26fef1edf6b7296d7c352712e1d37198d83b9c7a7c22efed344906390632d88acea4c7d125b6b6cfd750b26500ed3d23b),
    (4177, 0x1eb32c3d27d43bd824bf9dc03b3fdf5470862fee5bdf85043b382abe9bec9cd5e90341a436eaf2f49b7b8fbe459c10912f6d2a0133267af34b7ab6875e86d98fb7585139c05a74843ca6e236a832f8c30a7cfa3a57ab7ba1d19e1f900906585922adf2886275504c683831a4ef76a9288229ef632da715acdea255a68e5e42fe78ed9b15c9587e5ed404de25ac9741c06a9765a2b56428e322506862ee07c0395735eec6bf756a71c8ab637dea2e741f981b1fe55efa1c51130905e0de119e4c7477739ead371744f074ecc9d80087d4a2153f103c0b3482e6b8b8f2370932061464731ab3ecb47c639b34a80dca26d6cba73164989f65a602a4cfb5c437fea1ee43a7ce4a7949cf9709de15ffb08eb7cc9501969be4649a33974dad914ec054b36718f8b4df35633898a1813243b13c74759d04b340f023f2a114af84006e4cdcb83c8ba3b2d5e73bb8b8c9e621ec1e82432228e17dea9fe36067e0b9d15efb1b544e395abbf58ddeb3aa700f81dd185829131c509ab5169ba5580e0ba4d691ec80ade9f86a4ea366dc79fd09e9c596a915ecd6a396d31bde51045255bbdc96307058c82ab918453ed5126869824027e1e62e177b57a9717cf9430c7d3055b11d94f084b9680e72286bb7c66d85eb85b57b4b3d7993320152dbd22420e689f7c77b64bd3d5db0960b025eace4df65f55073708287ef69dfd18438abeff3700ee7f4906f70af92f0d335f),
    (4129, 0x1fbe7ef4baa7bcd32b3671ae6ec29c3932782cb1ad5f27e4e2a6d4765e817f0d7c60fe117292390a269c9eb820ffe4d6a56625a78d90e9b09af7415cfab8578dbec4b116eba01d09e92208313e09563025a71b835ef33e002543aebee4c3d9f76598b1a1248b75bf16df0943b74b38564e36adacd4498a86ba372a05d8ba06db2af7c58679091de7f37b20150fdd520ee35c6120131439197af0135c98f57844618f61e85e6e0428cee6bd3d7ee55045719c953f27a33aa6a097943fce0bbde8b4df0b423c0e240974c65729e98f6ef848a2dfb95649c06b78acc2786a0098e096a56cf2379f2292ccc5c75f026640a23a717cf8777415cfca432a6154b68b6c2776fdbb90db45b4aa1953094fcea0bbb87cfa397114099903eb8e8ccd2513e7b13cda95a41c640158790cd47b580e49aa77ed14487ddbc65e53a98cba4091c0f10b43ecb45ef741cff0a7a41595731793f2a4e63a882a9dfaf2f59dcc5081d9e85e1bc618887abc64eb203d7a6270a3201218eb1dc12aefc2a0137b3f9ee24279868fbd536d81746e8153b175854648acd6d5b1c9a8734bb70a43eda3f6bb44921634669bbe6f0c9df5d70a9001f33deb0763969031aa41f23041125e42e0175da2348df6c7a8757cea0bbd64365c26c796919a95ac9ffc1075e4e5914271253a21fc18fac3fa05e9b8ad951c9f93ead634d0793270e50dd9d639b3532cf79574bdf9f7f),
    (4217, 0x1a3479d0ef4ad816b2a89276cf4518b67d7633124970ace7c2bdc5cc5f5338f5ead9adf07d291825820df9177793a5fad1662acac5dfc2d09ba9d9686f16bc8bf373df0e66deec14ef9c77580a14358a043502caab4c1ca8b8bf483b648aaf229c5cf4b17333d766909a9fea906689061a3b221fcb1da701b7fc4db66f96433bad28a93a9ae903f1f0a79fe3a6c119c6b2fa0ad4adfdde14523418c47c8f063101947dd840229663237d93d41e8633523a467af896013f68a4c7526367fc70325a949ec3b892280ca96d6d7e8ce9e0a248521e225faba7760c05a1e2065810e40e603f6d65754fbb866d1b8a31fd105b3cafebc0c28f3cb1f2bf5de1d4392a7f62dd7202631d3b631b72e319013aed1bf95270ae1eebf53e34f3c50c0f5fd4f36822fe314762d98777caba9adbf019c09c2069811e1680c1bb9757e911e12849141e5cc5fadada54c05124770de4a5693038ff9b192b8c945bf201a47d7989712b3185e0af26fb1319a510086ef8a6023183c4f88c60b128a1eefed4ad417d358e620d971fe7943e3f025d65725452d77309a7d9b6c8ffb60396e34fe1137161824598255fe564259baf333a34bce8e513d5449b704bf47454e0cb554d02b08146b0a1406bb8e7dca0dded99c3ef3b3f44f5a3d85a6e57642d0fee8d4d519a2d7e9727bba27ec106906252f83ed66d5ebc732be8ce8ef50f9cd43a492331baf9b4628bcdb9245535a06d4bdc2e78b17),
    (4219, 0x30af7614c083ac8e5ffb3eb5224f6f12dd115064b512609da7b2ca009310b8a24d5da8b89cfbc68f64c9a8e293bf390d279070f31b72aebb2de0fcbe703a72b78f0d8c49667f347a7d4e11300f962f45d79f4f7d723b03f329b53511e438eb1de6d469ae90bb51e1fd3085b636022420b31946ea555a705281eee563d1f271c12e41ef4c3b0bca7996929001e0dbc4229448db12adede0afbf042993f2158a881dd47d54de148158d0f2a120ffa541b0a73c20cce19dfdf8038ea13b0770ac5816c6089ac62976526cee7560ccfc56a81019b0be6e8925d7a496bba2e28ff7bf71b0a97cdbd653338c8d9c7290eaccb32ba8425716d883f408a804b384b94ebcb7439afd12059f0af065fb740a63d12c28d62de32dfeaefd03ee49715bdea2b32cca8f6b1c64ece33359424c16af27102100eb8ba2296da145b6e8982f267f7ea95c0ccf95188c9b5916b9ca6ef9c97e5caf11f237a8e3fe0404678ccfbc31af27d5a00fb7ab0f4e57ed784d541d447eeae57b0366bdf020af8484ab724edd6bbdc24f87ff6b69661ac2f23cd087d8b7c71b0743958887eb5f1a555a89d6732fbdbbf93925ef340787522f68a69d4984728e3d87753526b303f23b1410d06145d0b960ff3778d41a1d301996dce4f0e12b1a3f182c0f84b228ab12730f1f61b4f630236b8ea6cd90e9c20c6e2ea454dbae2f736ffacb21a46f9b752d9f57744b7090dbb528320058eca3efcd7910af3),
    (4153, 0x1ef2ad77238cf8f9713e57c2ba46fa18b90d6fe599bfc4673f25c4a7fa214e126f594298b6eba18a1a1b6fea94d4a0a87ea8648a90c731bfff61744cc6a44c75f2e9db1995721a527df2f63a715b12340e705b6da6efb63248c3d99234076201fab36744a0c352220c16c4bc2c5a2fababfce00dfc80829694a724c5c7d5a89be972e71a9e381f1f5d8ce8600e70cc31efdfa862eca16b74a8588f285d6439c157f0ac45da6cf2cb24f2e7ba6cf52d349353d43f9a5f0c30798510fda534114fee262d39a0fdd4c66007c1788c34656403905da381c62b9126d4db3462bb273f323eab93f545579fead2050700761da2089621bd2583c5ced5eaddca23521f6bb348fc37b0fc4b375be12b114eed5eadce8f0692f611a44116e1b80382812d5fe7aa8abf2755f133f3937518b36cad9227518e0716e827009a98b0c47a0f80198caefc1672d191dfca20b296fc22867830c3e967f0af2b24b2d2bcd9779d3c934d3cd96e88d43faa0e709ae853c46854bb5a14dd1857efde30cc39c0185cc6ebe3e071e5639d3a5f6456af8e8c9394a5a50404fec01cff5757d168d0f48da0c1112b0c148b9b357e011b80b1266f0c4931b7dd96db6839c0b1236a3971bd3ef929613aa6636e5d3eb8c8958cc8ba1bfff6338c25449855f85414aca55fdb616146175db4650a6bd921ca117f948e93f3988ff6669fdac274617d89750fa9f23a7c7cc713bad53df),
    (4159, 0x131b529f371883bf0e3b16d1940e8aba01ad5edf523db242d26015bc91c9db8c440699a333a8f6fa624c1bf3ce19355cb35d38115262cfa49746b493e38bd4f524201039c683d94e4b0b8c81ef7cbb88681c24b4139baa4ee1f847834b7666e58b5e67f75ed5120362197959f0bbc975c72f252cde20830fac4fc48ee225be231820094146501f92a529d00eb2c730ad748f40cb84f09503acbf3ff08a8bd5c17d9402e44931da64560ed38bd89c74b8ac56af90607fc11b71cb6e383d2dbc73d1ca67fd793eba2b37f8b332065c445e7d0802872a8672c6af559b9ef5827b76a47a5dfb087659a1b2ec5d05815a45aec8f575bab46591eced1c0837dfb9495b17d11c5555c77417256d620413efc748c87659d2a25150ec8a5da57e5f45c8b27a6591ef2045a1da9121be508626550a9cb19eab1ebfef4185ddc59fb332e0132ba283614019ac7431c24b43e3892c71277c01f9f60a95cae2d1c6e42e348f95d9a4736dd8bfd6417c542eaef00302ca3f56f0de2cfd0ed14af31cb28ff46b5ab607f59d7d6ffbe73b825bb88edc0dca0f3efb84cb5b0b1c516c22f0656167b93fb754851019852e5899912d3e1de0788daa2637d2dbc7e9ee22c1087ece2f2d8d643e9c63f7fbdb50d42e3836d29d16da0cb9b577e34532c553678c3027cdb9a090ea333a669fddce246c76c257f9b4bdb243b504854a7fa2ae8fd67497238f023ee71306b52737),
    (4259, 0x22a62382a3a02ea666a132faa316768382d327adf1a6152277a1a88694c72bf46bf24ce0a680674845b872d7a888b2e7819072b9723f6f976d8a0b85f270148a936005e3ce4b16ab77c36eaa96958a3e9b88353bc4f71994237f6a2a34f657d17ea87dbec4f3313991b2b401c70578c186597a33ae752e8914b794effccb7a6629b4d3feef8802e10e12ca60b9d7276581844ee0d21372762882789c3f66f0026d343a2bf58de1251b8f4584bc686c8eb6a191459372b273e09b40d798c01ce8c552373e844924035eda14e5f5b9a13d28ed24f3618aaaad5bc1efdd807e1abd6b8298398167e1a56706818cf2037b78e8ca34803ccb4741054e5e359023c392f32c21da0ca1510202103f7bfbf757acfa47bcb30b63c3bf653858d5f7d1d2cc3fed3ace8e1213fb0ce7e9f195a78197e63e6be2942a781fe44087c254aaaae7930db48eb437a625058d7a4853fdb6dde8313b55ce8c7fce614fd26f831b2b1365d767a928ec9e9c2de5d0e275b784e502ba3d349bff09903c6e1beeb91b137b4f88dde7e591b1462f9acb78f78bfee088034d26b99a12cc008d612d76e8b518a33a1659e7ce15f1c7fd2b276637330dc8241ea81741590d3aba9013bd66710dc2353ee2683ae5696aa893c112a972d8c385ff936aed7f1b05e2fae49160903b162b1f67e18b2eeea14b1e25ded19fe9af8cdb029d02b1cd69eea7a11bb579a704a1b34be3e91973aa0b37a999a8bfa3abe3b9abb)]
  have sound : masks.all (fun q => decide (0 < q.1) &&
      (List.range q.1).all fun j => q.2.testBit (j*j % q.1)) = true := by
    unfold masks
    decide +kernel
  have hits : (List.range 4091).all (fun i =>
      masks.any fun q => !(q.2.testBit ((8*(i+6).factorial+1) % q.1))) = true := by
    unfold masks
    decide +kernel
  intro h
  obtain ⟨x,hx⟩ := h
  obtain ⟨q,hq,hn⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp hits (n-6) (List.mem_range.mpr (by omega)))
  have hq' := List.all_eq_true.mp sound q hq
  rw [Bool.and_eq_true] at hq'
  have he := List.all_eq_true.mp hq'.2 (x%q.1)
    (List.mem_range.mpr (Nat.mod_lt _ (of_decide_eq_true hq'.1)))
  rw [show n-6+6 = n by omega, hx, Nat.mul_mod, he] at hn
  contradiction

-- The contribution from the prime support is at most 4^(6n). A single
-- Stirling estimate controls the entire range beyond the numeric cutoff.
private lemma growth (n : ℕ) (hn : 12288 ≤ n) : (primorial n)^6 ≤ n.factorial := by
  have hn' : (12288:ℝ) ≤ n := by exact_mod_cast hn
  have h : (4096:ℝ) ≤ n / Real.exp 1 := by
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    linarith [Real.exp_one_lt_three]
  have hs : 1 ≤ Real.sqrt (2 * Real.pi * n) := by
    rw [Real.one_le_sqrt]
    nlinarith [Real.pi_gt_three]
  have hpow : (4096:ℝ)^n ≤ (n.factorial:ℝ) := calc
    _ ≤ ((n:ℝ)/Real.exp 1)^n := pow_le_pow_left₀ (by norm_num) h _
    _ ≤ Real.sqrt (2 * Real.pi * n) * ((n:ℝ)/Real.exp 1)^n :=
      le_mul_of_one_le_left (by positivity) hs
    _ ≤ _ := Stirling.le_factorial_stirling n
  calc
    _ ≤ (4^n)^6 := Nat.pow_le_pow_left (primorial_le_four_pow n) _
    _ = 4096^n := by rw [← pow_mul,mul_comm,pow_mul];rfl
    _ ≤ _ := by exact_mod_cast hpow

/-- The finite interval left between the modular certificate and the analytic cutoff. -/
def H1 : Prop := ∀ n : ℕ, 4096 < n → n < 12288 → ¬ IsSquare (8*n.factorial+1)

/-- A restricted radical bound for consecutive integers. Only pairs whose
prime support is a complete initial segment of primes are needed. -/
def H2 : Prop := ∀ n k : ℕ, 12288 ≤ n → 0 < k →
  (k*(k+1)).primeFactors = Nat.primesLE n → k+1 ≤ (primorial n)^3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338489.main := by
  intro h1 h2 n
  constructor
  · rintro ⟨k,hk⟩
    have he : k*(k+1) = 2*n.factorial := by
      rw [hk, Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd]
    have hsq : IsSquare (8*n.factorial+1) := by
      refine ⟨2*k+1,?_⟩
      linarith
    by_cases hsmall : n < 6
    · interval_cases n <;> first | omega | skip
      · change IsSquare 17 at hsq
        obtain ⟨x,hx⟩ := hsq
        by_cases h : x ≤ 4 <;> nlinarith
      · change IsSquare 193 at hsq
        obtain ⟨x,hx⟩ := hsq
        by_cases h : x ≤ 13 <;> nlinarith
    exfalso
    by_cases h : n ≤ 4096
    · exact sieve n (by omega) h hsq
    by_cases hn : n < 12288
    · exact h1 n (by omega) hn hsq
    have hpos := Nat.factorial_pos n
    have hp : 0 < k := by
      by_contra! hh
      have : k = 0 := by omega
      rw [this,zero_mul] at he
      omega
    have hs : (k*(k+1)).primeFactors = Nat.primesLE n := by
      rw [he]
      ext p
      rw [Nat.mem_primeFactors, Nat.mem_primesLE]
      constructor
      · rintro ⟨hpr,hdiv,_⟩
        refine ⟨?_,?_⟩ <;> first | exact hpr | skip
        rcases hpr.dvd_mul.mp hdiv with hh|hh
        · have := Nat.le_of_dvd (by decide : 0 < 2) hh
          omega
        · exact (hpr.dvd_factorial).mp hh
      · intro hm
        have hpr : p.Prime := by tauto
        have hle : p ≤ n := by tauto
        exact ⟨hpr,dvd_mul_of_dvd_right (Nat.dvd_factorial hpr.pos hle) _,by positivity⟩
    have hb := Nat.pow_le_pow_left (h2 n k (by omega) hp hs) 2
    rw [← pow_mul] at hb
    have hc := le_trans hb (growth n (by omega))
    nlinarith
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨1,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨15,rfl⟩

end OMA.R_oeis_a338489_R2

