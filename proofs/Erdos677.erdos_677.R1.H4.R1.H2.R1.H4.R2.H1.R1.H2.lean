/-
Erdős Problem #677 — Zero-Subgoal Leaf Closing High-m Quadratic Strip across [2^28, 2^30]
Author: Ethan Cheung (@Ethan-prog-netizen)
-/
import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2_H1_R1
import Mathlib


-- Credit: Ethan Cheung (@Ethan-prog-netizen)
-- Target pin: FormalConjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1

/-!
Erdos Problem 677: High-m Finite Quadratic Strip Extension across [2^28, 2^30]

Pure-kernel Lean 4.33.1 formalization extending the quadratic strip closure
`324 * k ≤ m ≤ 4 * k ^ 2` across `[268435456, 1073741824]` (`[2^28, 2^30]`),
covering the high-m band for `81 ≤ k ≤ 16384` and bridging cleanly with the
`[2^26, 2^28]` band to close the entire quadratic strip for ALL `81 ≤ k ≤ 16384`.

Architecture:
1. Single primorial-GCD primality certifier up to `32771 ^ 2 = 1073938441 > 2 ^ 30`:
   uses `primorial191` (product of all 42 primes `< 191`, `191 ^ 2 = 36481 > 32771`)
   and `primorial32771` (product of all 3512 primes `< 32771`), verified in 64 chunks
   via pure-kernel `decide` and combined via a balanced term-mode merge tree.
2. Even-offset-packed prime-gap delta ladder (`≤ 80` deltas per pure-kernel chunk):
   - Contiguous band `[268435455, 1073750017)` covering `[268435456, 1073741824]`:
     65629 prime witnesses in 821 chunks.
3. Public theorems:
   - `erdos677_close_quadratic_strip_268435456_to_1073741824`
   - `erdos677_close_quadratic_strip_2pow28_to_2pow30_k_le_16384`
   - `erdos677_close_full_quadratic_strip_k_le_16384_of_below_2pow28`
-/

namespace Erdos677HighMFiniteBand2pow28To2pow30

open Finset Nat

-- =============================================================================
-- SECTION 1: SINGLE PRIMORIAL-GCD PRIMALITY CERTIFIER UP TO 32771^2 = 1073938441
-- =============================================================================

private def primorial191 : ℕ := 5397346292805549782720214077673687806275517530364350655459511599582614290

private def primorial32771 : ℕ := 0x1faae6e01efe0b5db3cc4b9687dec9788d4bec0cf8b17a92fa6f5e14d83ab9ac1bce395366c9c53c3df543748f8d1a35039880d99ba442201271110b86335e6e3f4e76b66b0d922472b9503698c98f83e7e2af8958198487d48492064139cebb7f3d1667625b316735735d64801be1bff690857cedd84456126ecfbfe03b24ea4f955d5729625f131d510a7dbc7660de623bf412fff95cbc5efdebf14792313d686ec46b41c2e04f1e6f5cdeb18150da96fd8b7a0ea7abaf3193abf5ccce395faa8b07772d81cbf6fa93c05ddf33df2bb4e59531471e44113e021a7cf6be4bba1e3266469a094e7a220fe6730115567025f6e8655d5712c2009c9372808f314c4aae4429e579a9e64c8e9f0efe93652afdda87c108ed637d9562474f0e11cebe61744875b6f43993732f9e0c46631bff044e477c8779bbaa372c9069f5de087cfd15436484cffa3041497a413b41489596fb26377ffed5c6818ec6958cd2c2f66c043632cdfe5390b1c6b85a7802b2e724e8cac69295f6872797f673a49f88c06e0f5506468f344bd20ac048b7d4663ca1135a3a3716f9226bcdc75c13bdb34d022e2b240de9a2b9239092ef15061aa5ac59609aaec8bc7ee2a5c61bb143321fa41f6c50dd2d36f356e74915fe0c06340ffcf1a5ad85ee640652b75f2b3df6327ac4bbc832dba200e7ba9c1978ea7cf03eb9a607263cb39b5dcbe1c04a33b6c5dad84fe67f7d89be123e578133dbf23708b8fd1a88a4f0e746f254fa0164e95175e87639ff41af63a6698009211d25a80c429b9ed4ba8d5eca11a3ed6fe3aef6dfb467134be49927754f99e5ba10dc25bb243167fee6f3d0db0155a1efcdbd24a6194d275ec155e6fcca80f98a85b046e79b98dee5da7551133651b352587f7161ff94949f5feabca590c29884892d8a9bfb66694ef40a3e26c10a75e9fdcb95f6d93029cd042a9e20b060eb8d1863dfd766d0a0a415a66c8e7c79dff538ad5bb696e9ee69b4895c4683acb7dcfa465e475f312e727c13463a7af10a1be93be9cb0cb1b0ef12563e4585b2b2d81a606776d8a241385e209eeb713d627aad50510c95c88aefb26e33bbad518b4e768f3e2b2e5828d9016ba689ca724d307d96e76c09237b82e19c1b87839fc64a58a36ba601f69b10947fb7081e47b01351f9f27f30d82c447ba2be3ea2242d422cdc6a18dd4a6c06c96b384f8ce329f07a0e7bbefb955d7c4f2be5facb2081012956d96416948b11bb68429088caa7521e75df0ac1fa9f7e80e778f9ebca4581bac825eeee368b0e495f81ec678fbd4b844798569a7582d181ba919315b8214a9bb5156b3fe169d98b667e0801c2bcebeae2045e8c8e7701ab528929a3f9dff1e58395b3cd2a4765dc7a63a40513b6fa2464328cbfee8078df776b6bb2d98751fc6b8ae08af528b894312efb5fc2c429cfc2cc11e5f57df9ec988e65d661f153d8d0c614283dbcee4ac869dc63f48f7866908a03ad2b868b13cb4ff4f1fc1768985008ac129bee42d255f31465e9a084f6475bc3f10f04632d977ab5bc3b143330ffa030693d52b01bbd69076270ef5684effd39746b04946bd8b42c5e487e527b5212f8ece4aee26030b269fd5504bdceb7383d73c374601544004866f596ddde2340a877bbed9690097dddcd79324330418ecda49c4f8ab9d43ee1bb712186d084490feb60b5b4ecd9efeb76aca2262d6f64e4f45f6ddee3a6753f16a3bd5f0a6b9ca0b55fb4b7de5168104312a3d99b1139d23e40fd9592765ce3255e32a943fb4daae979119c0397a1ae45056b8ecb1cba325ed08a8175dd4305c0750cf535418ff0ae06374bb25fd21876b28b2c0baf53fa7fdc8ac699e5a1d60d7923a151f1a783fd854a9a606d7d27a14ddd563615e5c758a54ca489e52cd6ba9e0adffb0f0829882053633e72eda2fbf05d83d495fcd89a186b6c1c24ab0e9efd6415235d425d1bcddbd6aabb653bc2ac4ad03a1c8464f8c077474b299d9f9c91866cd3ad0024e628d7a5cbcc0ed89c38aeba6647ab20b0e0d12a066cd3cfbb5a4b9d923f072293ad0b1e1ebf14c2ce8bcc52d12c399e1ccbc515c0bcb219fda05ecd56fe844b056cc0bb2a95c45e3ea9eac942918b7d8e8f9b1ead66a323afc9eba847384b726b31f0befe1a0c837c54f012881df771c9feb4b16612194d7516618bca3eed82101c50d53a76871c0cfdf62abfa160aaf8293a4bf5edf3801161b9964947c531e3d85f145b295a4f606b9bb48d9f6f80fd3d65f1b723f7fffb3568640ae7d1084697d2c6e75501f85b20ceb35570b18eba435a816c3971527b5547cc96388f17e887d3eb059fb1b48896f61af0a5517cd29feccc540713a794d2d74b2aa2dda103d37c19c495c762f142b8634b03560c0e8e306863447eee6215115b76e3e0286d22c1de373fc2b5ed352c89d26c7453eecdbfe1e6efbe0b582246a4bb33cd53bebc040e2cdb4f5faa2982fd915e766e1285c57eb236fb0703849367cf9dd82f578ec5e7c6cb44b30582fd1f7ed6ec1bfd2e113cf2e6a21db7258c577262bf2cb82e4d4defa72f33084115c8da6ae5424ea39e4797c6e6faf2ba5c74e5037d2e97fcf8040c07dac37e112c245b52b38e886b583d652d8a5dc348a798c31b8d5ca20042adfb9a37101dd8c1a482d090046defe2330ffa08d8987e1bb29604641d6eabd1410713b72f0a3ba74edc781d81481d26a4d932687d933aa425f7c9c11009f720a578eeab596a0eec3f28e14eb462e02f288d1d2cc1510703cce0b7b4c287f1a50a873b7fa55ee3e0a3f93673e7e7323b888a82a5d144929a4051537d5f8ed2dda49972c3f6cc989259c98f6bc840f33c73bee5e445d910641e92b20288d13e10af4f8772bf09cb651041a8a81acd69ab9a50fecb299652987d04f1a55bdc0796876aa1bb57e60571d0568d999d8f39b669a95df109a8910c1d00ace7797e3dcf6d0891464f8fbbd50440308ee209ae4c1bf8863e835648d71f6bfb68ff8626b5a0a40a826e6cf7d3586a33a0f7960722db9907796a68663702ec9c9d3e10f592a38b587b2945af70055c3da8795e3fdab905587788a90254fbbe0d5e868e77c8ae8f088bbcae8c00321a3b8ea7fb89f4a8ed30c691583bdf580bd59588f1439f8e0cf095cb8783ccebadf27fdab6c881cdf047ed2571fa1ea2b809388a0a87628762a5f34d05e631ca07c3180249259287953623e44f525aa2c461d9ebd4488191b2a0d1a104100127017e066fd1ecb37609f31baa64d384eb2451ea8300440ae4219d4bcd444df426a4b518edbddc6d0ec27383b0198b278b364cadfbcea58217b67f58af9ef31cd97ec646ef260e2610f8e588d6d1df8b2a3a62695726c937fb2053e9703e7317faecabb4872c43acf40919c3230d03732b674a8c0c840c1de8b23808618973d48523356327b07dda726dbe397de23958e6d0b0ce113bc248fdd73e61f627e7d8c79cce6dd3a4effb9f663b7ca9f136e32c8c97ec450910dd2bc0ee62df4f1426846c01e344b4e977739c47256f373d4d04c3fb4b481f7a8f21490a5d19bf7055447868bfe39492bb4f24383a661107a8ecba7e1ff7483c58118b3c09d3863ea8b182c546a2bf6dd4efc93b40d134c5c417309d80447c591898b0545e848ac5959c25de71b4906092a50c7e574b7853b6be685325d360ca1c9ff41b473ad664e166156fa51595212fe29eeb6ec8da3d1a3311b82e499a140838d78d560554e10ade98ea430d87dd3a15a7a1a79ebb95998baa64a6475b4e83a9598102be416ac1eb7ac50a18f13019106836b53c4540e744a6f9916e74d54899df639bf298b97874ad39e2f63a1acf838ee4f4bb293a2adeb9eb669998b73c6a06bd11413c1b9acc7fbd83e36ce3db6101948cb6eb2833a1a757b560c80417ef0f7037e140b05a765034128444d463cae8155b3a4920e4f3ea1e167f3cbe4751ac99a3c8af0a6124faeacd69fee0ff1e5f076a5f4e3408b25ee17d557e15972436684d0ca02f7805fa89e718b3f3068907b98246d667cd6e2d9e94272eff96ac1a374eef5b9bd4cd7df1c08798a0b1b481189ae4a7aeaa51a5d0cb2a48ff2f9a1d908c8535985432ea9b47477ec77bc471813d55c044c0c0b38ba3bbab98775810a2ab92b34c07f163bde33deda59e8cca18e24940430e2c1c4fc922eb9fcb36e3ba14e97f314d05d1b473f3a0a426b23b078213b7b92f2fb2def38d10dee1548cabf74f844bf39071057461b899e414861b6543ff64e79baa0873be535d5189699fc30cf93ea8e930949040e143ac3fa8c31ddfcabcdf213f11be004d3474a387200729e700149bca49ddff68d86eb3a04ba9fad80181d1da404e8e303a1b3ab94403019983de601fdca4caac4e8951e71ce4e300011fdbab8e665f57dd0e34d7c9b94ae4a9c3f582236a723a484dcb6654fe42c313b8f83d229f6b753c04fb479b8c40cbb72364a88dc77f35b0618819077ce8d8ee91a11171d2a7c79b2b890ba0e2ebba1794f8d611e5e19e1dfeb1ea210ff07970bf4752fc675f164dca5a0cd8f73c3a142f5dbbc5d10db536445a75a48635d5e3c88e108a65096b4b63595a390e64e4a751c207c5504bc152d4ac487c9f2c33d7b32f97d013cde7203bc1bbccb4d13d17b28386be312145453dfdc656749946098e792748e2e24c4141f0affb825c468deb628a3d0d147ba9815060b5cf7bdb8f73cd7eca47dac17cccbd6d2641bbb96411dcd0a1667f10c84f0a54e84e49901756ecccaebf92ae25f521e0ff3852e2f04316fc7e5eff19e6b21967d9e398f545c41dd99dc5cfc5feb071d1bc15cc3e13758399a678a9bd9a3c1842a63141a189956f6c3b05fcae67508a1c1a758f99a533e62d8a491673eb401727e59cf6c9b1d91899df877c8acd464e011a0bf6d179943506675369c3ac51974e60bfe10a4388f8efb91e369a34e2a6dd8ceab15596c25ee27615e1cb5c76186a4a0c42c15b61e6a4ed0bb7476696caa0ae74d0dc5406325210505ec6be0ead14955c6da9668c468cf33dec180994f85a882f5a60debd332d8f1462b2196a0bcab01d16835ec4cc72ba3d0a01b76eb9ce7ad11ac4f621e256f187cc9c8493410ff05cc7f613206cd850d09683ff11ccff8fdb5a9d0450b1a8123d920fa7e14fd502445818d16e33d3e952f35c1d3e086f44e7275e9792f55ce998438be72ee12b7fba18e0679d3016a186bf1e763904d8fd0dac53a2d0da5d2e2a6c78c11c648761a4a9fef275b5635436488c9c19c9686db8dfd9b6598db70ab166d4f46e6fd5ebce04b98e0b85b72bba49be8b237897a02983a29965c205dc6888bba6b8f3b4996c656bcb1911d0f50d4660e29fec07ff92d9c4a98ac74902842153156d9022c73c4989e64b69e351a879d03d2b2de5dc3612b8d3261d11859efd7e8828627546cef8588f87c842ead73f3144dfbba906b572d6954df2b1880eaa62698c80a3ac25427fbde8c69dbd5c8a02047e532c35eced4e79e06d041b384b6263afdd1433c03635c66632699b03b9d7972b8d4ce150795b18610d8b2bb9ee1f57d7cacd14616fe9c5b367873c56c1ca6d9c8d7c3bdabc2988f0f1416c86d8213ddc71baac36cc3f0186fba8248e5767420c50f606bfd4a0944f1670e14b6c78afc26084430d6e2c2ee8d0ca2e2c6391df07660dd45e5d5cd3d05be7fc4daca602eecbb2f9d1d5bfa5240f38a0c18b1dca8dc35bc7233e0c048ea059ebf12ce51628cf8aca6e0fff91644793ef5d112f3c70a579f404e3424c07d5d4d86acf60abb414559beddc5dbacaad52dfed37cbb7135c977bc9091afaadd7eec60d7c45bf4c1b145022c9725499545da5b628fefd5d91efc86e550c927df651d4359dc50a97b63510e142da7e206f8c690fcbc5a0d57ecf1bc0ea77becb2d53dd9ccc91305098c1a098cbf832d8d9ed5b48a91ad89be1d3e2bbfde1db5fcb741119b5d390e6c76d74d31bf963a5a99698a12a401838cb7204fec80de1a8fc5acceacdbd185eafa068a74401ea3f758fe5e54e2648f6865bd7ff76649f13fedb853421ce85ab0a301d712badc0374de225829f05e62b15b2062144d8f8820e4cc2705429e0a5148430e1859bec30ae34db77afb8f2e973030b9c9f2f5318cdb692409a06203cc3d1cc375ce4ba0452265168c67b369ef7778b8b8c2bfe9a4db29fe7bb6a74fdcbc31fa32210c6def77cfc7be5584890dedb42d6faf2c54746654bef0f5e046618cb64f95237522b15ccf79919c6afe89623bf7cb214c0e33a51a98ab6a294af0df8c01732b542b4703ce6b2da3f13e03ef15106f2ae3afa7138f11aa66b171eafde6742749e4ce2041e1e7df050f1c40b59570a93a8c8036f0ca1c00f511a299e307e9cea8aa6443ff3c7d86a324ad413b35540bbe0e37bc72acb70e4598d51b4d6eba2263874530a1fa4ffdbfd76548a928baa3fc57eedf065a65af107f1db4a6145406e1ba501af3f6c33a3bb88419c68ccbd0e8f01e8cb8e810e35dca774f33547e49472b9648d38f28e52d1d669b0fd89b167a15a3de61b03d3018b0e21ad9bffd069a028445541cd3c05b765d438a095578fd94ae9e91eaa6145b25ca1ba2328a15abc945df85557bef9147d00f2c9af55bdeafd06419cfd87b5e00d1b7ef6dd59926a5692ba7908f9a5dda615005d32046134a23b96d01ee6680618c98551c0323a48f64e7714850a707974c46d1de074e59a5ee424652b7ded91b4c0574fc278baf1ea03d4051369c57f3b7f3061cfa2fb4ca26090fa6033f61f8b8357093993ecc9b655b00a9139a3a11f558df786e13b38a665bf700234e7dfec95591fddc3b012f2a6c950d32e6d8008b52ffc2e59192523c573d6270a75fa0edb0ace53a463539ee7db6140a55137fedbfc429f83d745102ea22ee8be7a272c406524744e3a7eac1ecbaaded92d41fac331324e3992af318f5f1bd6097d3c73cd52181290f58d7134256e4587ae2c3e2c8a24fd2bd64a432432d8505ecfe21496aaa38e7f63667d80a20fd96ef20306e2d708214152f8e51b4dfad8555ce938c258b9472f4d5829654a6ec870ab84ea784494ddf24b34e2194caba32b418c3472062ca1de0e6a451237623896020a2a70df87a1ecf5c96bbadf3d5431ae953a116da53733732d48b2a7229ceb1d36141d91da86c0825e13e5935d51c75428b2f3a78d9cad329d574139653580724385a1842484408bbef823cbe4b318a90bde071dd5825568d5cc56b22b935e28114a474332dbce08de406daae238d5b2a64c86d43b9c1df097dfd95074f9dc1687902247d4d7188c4f27cfe11f3589cce5928eb8063441798e1f338432c78af7db8106cee9c91262e7ee2890a1f61259b7157ca590e02d8ea00f5c9bac9ecb95180467afc6497afb65b04709783e13704b21f22a94bbc68e4cb1047ab7d4b94ab0a526a9a9564d7225137fd029f1096a7a1373014d5a40a9303f93ec7f2f32f077603f03b3851975f1fe3c325262b2140b424fc087b665e3e91bea0be245bf7901c8e25a90f70700c579a96471e27ecdfc9f69b6983b03f358bf46c5d1090414a0bd8021553a263b13cda7ac4fc069c34570ab2256c1d45de6b79272cd1f4ed4ea503a004e866c5902f1791ffc79f08fab1743e93c4485c01d3ad3c51172e8ce9aa3c92968109784bfcdc4207330c9f46f331c32e311801f4cdb3cfdadd93b327ea433ccfd01fbbfb835205414c3cdc5349e51369218d0f2590c33dce79d698f93d738e10e1804720b23312a20b41fa97dee758c47d74462f0f9f3fab0bbdd1e3baf847e0008e8061b867b6209a32b8ab4ca401500cf96e270dce46a43616c34e372a1ffad9ebaccb0e954100156ec0bf2092b0ccde83ae3ed3ea7cd526cb03e33f437d691a774ed43ce3ed07cd514a0a85544a068e4b9235633f304401b1e83b86cb32a45d901f2b9c1a2d5fd63f521c31261677589ba72256164ad6aaf334a14c5dcca7907fc950b2375aff84ce1da033cbe1e02b5e90863c99e8b3e103258efff1184ca87cf95390d0397c16a16fee7cf6572b887cfba6f333387cb445c86bc06ee188a9a641dc2d15f92c17a1f6422d9325e94baa3576ced8f2ac2ae71ff280564fab2699f27316241f1dd251bc922b07320b1a50f635c82901a6b89b7745e3dfcacbc332e44c1fe16089833bfd43bc11aa6d00602088a9cf3769ae642f3f2af33a0695f777078635f0a74737c26cacd3a08f61cba15ba0c1a8cb224de28f66246de82e03f93d0e1738afe4257b0c21666b9c4d1b6

private def fastPrime32771 (p : ℕ) : Bool :=
  decide (32771 ≤ p) && decide (p < 1073938441) && (Nat.gcd p primorial32771 == 1)

private lemma minFac_mul_self_le {p : ℕ} (hp2 : 2 ≤ p) (hnp : ¬ p.Prime) :
    p.minFac * p.minFac ≤ p := by
  set q := p.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ p := Nat.minFac_dvd p
  have hmul : p / q * q = p := Nat.div_mul_cancel hq_dvd
  have hdiv2 : 2 ≤ p / q := by
    have h1 : 1 ≤ p / q := Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd) hq_prime.pos
    have hne1 : 1 ≠ p / q := by
      intro h
      rw [← h, one_mul] at hmul
      exact hnp (hmul ▸ hq_prime)
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h1 hne1)
  have hdiv_dvd : p / q ∣ p := ⟨q, hmul.symm⟩
  have hq_le : q ≤ p / q := Nat.minFac_le_of_dvd hdiv2 hdiv_dvd
  have hsq : q * q ≤ p / q * q := Nat.mul_le_mul_right q hq_le
  simpa [hmul] using hsq

private lemma prime_dvd_list_prod {q : ℕ} (hq : q.Prime) :
    ∀ L : List ℕ, q ∣ L.prod → ∃ d ∈ L, q ∣ d := by
  intro L
  induction L with
  | nil =>
      intro h
      simp only [List.prod_nil] at h
      exact absurd h hq.not_dvd_one
  | cons a t ih =>
      intro h
      simp only [List.prod_cons] at h
      rcases hq.dvd_mul.mp h with ha | ht
      · exact ⟨a, by simp, ha⟩
      · obtain ⟨d, hd, hqd⟩ := ih ht
        exact ⟨d, by simp [hd], hqd⟩

private lemma primorial191_eq_prod :
    primorial191 = ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).prod := by
  decide

private lemma gcd_primorial191_eq_one {q : ℕ} (hq : q.Prime) (hge : 191 ≤ q) :
    Nat.gcd q primorial191 = 1 := by
  rcases hq.eq_one_or_self_of_dvd (Nat.gcd q primorial191) (Nat.gcd_dvd_left q primorial191) with h1 | hqeq
  · exact h1
  · have hdvd : q ∣ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181] : List ℕ).prod := by
      rw [← primorial191_eq_prod, ← hqeq]
      exact Nat.gcd_dvd_right q primorial191
    obtain ⟨d, hd_mem, hqd⟩ := prime_dvd_list_prod hq _ hdvd
    have hd_bounds : 0 < d ∧ d < 191 :=
      (by decide : ∀ x ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181] : List ℕ), 0 < x ∧ x < 191) d hd_mem
    have hq_le : q ≤ d := Nat.le_of_dvd hd_bounds.1 hqd
    omega

private lemma prime_lt_191_dvd_primorial {q : ℕ} (hq : q.Prime) (hlt : q < 191) :
    q ∣ primorial32771 := by
  have hok : ∀ j : Fin 191,
      (2 ≤ j.1 ∧ (j.1 ∈ ([2, 3, 5, 7, 11, 13] : List ℕ) ∨ ∀ d ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), j.1 % d ≠ 0)) →
      primorial32771 % j.1 = 0 := by
    decide +kernel
  have hcond : 2 ≤ q ∧ (q ∈ ([2, 3, 5, 7, 11, 13] : List ℕ) ∨ ∀ d ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), q % d ≠ 0) := by
    refine ⟨hq.two_le, ?_⟩
    by_cases h13 : q ≤ 13
    · left
      have h2 : 2 ≤ q := hq.two_le
      have h4 : q ≠ 4 := fun h => absurd (h ▸ hq) (by decide +kernel)
      have h6 : q ≠ 6 := fun h => absurd (h ▸ hq) (by decide +kernel)
      have h8 : q ≠ 8 := fun h => absurd (h ▸ hq) (by decide +kernel)
      have h9 : q ≠ 9 := fun h => absurd (h ▸ hq) (by decide +kernel)
      have h10 : q ≠ 10 := fun h => absurd (h ▸ hq) (by decide +kernel)
      have h12 : q ≠ 12 := fun h => absurd (h ▸ hq) (by decide +kernel)
      rcases (by omega : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · right
      intro d hd h0
      have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero h0
      have hd_bounds : 2 ≤ d ∧ d ≤ 13 :=
        (by decide : ∀ x ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), 2 ≤ x ∧ x ≤ 13) d hd
      rcases hq.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
  exact Nat.dvd_of_mod_eq_zero (hok ⟨q, hlt⟩ hcond)

private abbrev PD (a b : ℕ) : Prop :=
  ∀ {q : ℕ}, a ≤ q → q < b → Nat.gcd q primorial191 = 1 → q ∣ primorial32771

private lemma pchunk (a w : ℕ)
    (h : ∀ j : Fin w, Nat.gcd (a + j.1) primorial191 = 1 → primorial32771 % (a + j.1) = 0) :
    PD a (a + w) := by
  intro q ha hb hgcd
  have hqeq : a + (q - a) = q := by omega
  have hres := h ⟨q - a, by omega⟩
  dsimp only at hres
  rw [hqeq] at hres
  exact Nat.dvd_of_mod_eq_zero (hres hgcd)

private lemma pm {a b c : ℕ} (h1 : PD a b) (h2 : PD b c) : PD a c := by
  intro q ha hc hgcd
  by_cases hb : q < b
  · exact h1 ha hb hgcd
  · exact h2 (by omega) hc hgcd

private lemma pm8 {a b c d e f g h i : ℕ}
    (h1 : PD a b) (h2 : PD b c) (h3 : PD c d) (h4 : PD d e)
    (h5 : PD e f) (h6 : PD f g) (h7 : PD g h) (h8 : PD h i) : PD a i :=
  pm (pm (pm h1 h2) (pm h3 h4)) (pm (pm h5 h6) (pm h7 h8))

set_option maxRecDepth 4096 in
private lemma s1 : PD 191 703 := pchunk 191 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s2 : PD 703 1215 := pchunk 703 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s3 : PD 1215 1727 := pchunk 1215 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s4 : PD 1727 2239 := pchunk 1727 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s5 : PD 2239 2751 := pchunk 2239 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s6 : PD 2751 3263 := pchunk 2751 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s7 : PD 3263 3775 := pchunk 3263 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s8 : PD 3775 4287 := pchunk 3775 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s9 : PD 4287 4799 := pchunk 4287 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s10 : PD 4799 5311 := pchunk 4799 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s11 : PD 5311 5823 := pchunk 5311 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s12 : PD 5823 6335 := pchunk 5823 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s13 : PD 6335 6847 := pchunk 6335 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s14 : PD 6847 7359 := pchunk 6847 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s15 : PD 7359 7871 := pchunk 7359 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s16 : PD 7871 8383 := pchunk 7871 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s17 : PD 8383 8895 := pchunk 8383 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s18 : PD 8895 9407 := pchunk 8895 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s19 : PD 9407 9919 := pchunk 9407 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s20 : PD 9919 10431 := pchunk 9919 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s21 : PD 10431 10943 := pchunk 10431 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s22 : PD 10943 11455 := pchunk 10943 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s23 : PD 11455 11967 := pchunk 11455 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s24 : PD 11967 12479 := pchunk 11967 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s25 : PD 12479 12991 := pchunk 12479 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s26 : PD 12991 13503 := pchunk 12991 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s27 : PD 13503 14015 := pchunk 13503 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s28 : PD 14015 14527 := pchunk 14015 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s29 : PD 14527 15039 := pchunk 14527 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s30 : PD 15039 15551 := pchunk 15039 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s31 : PD 15551 16063 := pchunk 15551 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s32 : PD 16063 16575 := pchunk 16063 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s33 : PD 16575 17087 := pchunk 16575 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s34 : PD 17087 17599 := pchunk 17087 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s35 : PD 17599 18111 := pchunk 17599 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s36 : PD 18111 18623 := pchunk 18111 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s37 : PD 18623 19135 := pchunk 18623 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s38 : PD 19135 19647 := pchunk 19135 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s39 : PD 19647 20159 := pchunk 19647 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s40 : PD 20159 20671 := pchunk 20159 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s41 : PD 20671 21183 := pchunk 20671 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s42 : PD 21183 21695 := pchunk 21183 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s43 : PD 21695 22207 := pchunk 21695 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s44 : PD 22207 22719 := pchunk 22207 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s45 : PD 22719 23231 := pchunk 22719 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s46 : PD 23231 23743 := pchunk 23231 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s47 : PD 23743 24255 := pchunk 23743 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s48 : PD 24255 24767 := pchunk 24255 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s49 : PD 24767 25279 := pchunk 24767 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s50 : PD 25279 25791 := pchunk 25279 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s51 : PD 25791 26303 := pchunk 25791 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s52 : PD 26303 26815 := pchunk 26303 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s53 : PD 26815 27327 := pchunk 26815 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s54 : PD 27327 27839 := pchunk 27327 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s55 : PD 27839 28351 := pchunk 27839 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s56 : PD 28351 28863 := pchunk 28351 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s57 : PD 28863 29375 := pchunk 28863 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s58 : PD 29375 29887 := pchunk 29375 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s59 : PD 29887 30399 := pchunk 29887 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s60 : PD 30399 30911 := pchunk 30399 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s61 : PD 30911 31423 := pchunk 30911 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s62 : PD 31423 31935 := pchunk 31423 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s63 : PD 31935 32447 := pchunk 31935 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s64 : PD 32447 32771 := pchunk 32447 324 (by decide +kernel)

private lemma all_sp_191_to_32771 : PD 191 32771 :=
  pm8 (pm8 s1 s2 s3 s4 s5 s6 s7 s8) (pm8 s9 s10 s11 s12 s13 s14 s15 s16) (pm8 s17 s18 s19 s20 s21
    s22 s23 s24) (pm8 s25 s26 s27 s28 s29 s30 s31 s32) (pm8 s33 s34 s35 s36 s37 s38 s39 s40) (pm8
    s41 s42 s43 s44 s45 s46 s47 s48) (pm8 s49 s50 s51 s52 s53 s54 s55 s56) (pm8 s57 s58 s59 s60 s61
    s62 s63 s64)

private lemma prime_lt_32771_dvd_primorial {q : ℕ} (hq : q.Prime) (hlt : q < 32771) :
    q ∣ primorial32771 := by
  by_cases h191 : q < 191
  · exact prime_lt_191_dvd_primorial hq h191
  · exact all_sp_191_to_32771 (by omega) hlt (gcd_primorial191_eq_one hq (by omega))

private lemma fast_prime_ge_32771_sound {p : ℕ} (hp : fastPrime32771 p = true) : p.Prime := by
  unfold fastPrime32771 at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  rcases hp with ⟨⟨hge, hlt⟩, hg⟩
  have hp2 : 2 ≤ p := by omega
  by_contra hnp
  have hsq := minFac_mul_self_le hp2 hnp
  have hq_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hq_lt : p.minFac < 32771 := by nlinarith
  have hdvdP := prime_lt_32771_dvd_primorial hq_prime hq_lt
  exact hq_prime.not_dvd_one (hg ▸ Nat.dvd_gcd hq_dvd hdvdP)

-- =============================================================================
-- SECTION 2: EVEN-OFFSET-PACKED DELTA-LADDER ENGINE AND BLOCK-LCM CLOSURE
-- =============================================================================

private lemma bool_and_mp {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa [Bool.and_eq_true] using h

private def deltaStep (a d : ℕ) : Bool :=
  fastPrime32771 (a + d) && decide (0 < d) && decide (4 * (d - 1) ^ 2 < a)

private def checkPacked (base d0 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | count + 1, lo, code =>
      deltaStep lo (d0 + 2 * (code % base)) &&
        checkPacked base d0 count (lo + (d0 + 2 * (code % base))) (code / base)

private def endPacked (base d0 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | count + 1, lo, code =>
      endPacked base d0 count (lo + (d0 + 2 * (code % base))) (code / base)

private lemma packed_ladder_sound (base d0 : ℕ) :
    ∀ (count lo code : ℕ),
      checkPacked base d0 count lo code = true →
      ∀ m, lo ≤ m → m < endPacked base d0 count lo code →
      ∃ x d, deltaStep x d = true ∧ x ≤ m ∧ m < x + d := by
  intro count
  induction count with
  | zero =>
      intro lo code _ m h1 h2
      simp only [endPacked] at h2
      omega
  | succ c ih =>
      intro lo code hchk m hlo hhi
      simp only [checkPacked] at hchk
      simp only [endPacked] at hhi
      have ⟨hstep, hrest⟩ := bool_and_mp hchk
      rcases lt_or_ge m (lo + (d0 + 2 * (code % base))) with hlt | hge
      · exact ⟨lo, d0 + 2 * (code % base), hstep, hlo, hlt⟩
      · exact ih (lo + (d0 + 2 * (code % base))) (code / base) hrest m hge hhi

private lemma prime_dvd_lcm_iff {p a b : ℕ} (hp : p.Prime) :
    p ∣ Nat.lcm a b ↔ p ∣ a ∨ p ∣ b := by
  constructor
  · intro h
    have hmul : p ∣ a * b := dvd_trans h (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))
    exact hp.dvd_mul.mp hmul
  · intro h
    rcases h with ha | hb
    · exact dvd_trans ha (Nat.dvd_lcm_left a b)
    · exact dvd_trans hb (Nat.dvd_lcm_right a b)

private lemma prime_dvd_finset_lcm_iff {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    p ∣ s.lcm id ↔ ∃ y ∈ s, p ∣ y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [hp.not_dvd_one]
  | insert a s ha ih =>
      rw [Finset.lcm_insert]
      change p ∣ Nat.lcm a (s.lcm id) ↔ ∃ y ∈ insert a s, p ∣ y
      rw [prime_dvd_lcm_iff hp, ih]
      constructor
      · intro h
        rcases h with hpa | ⟨y, hy, hpy⟩
        · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
        · exact ⟨y, Finset.mem_insert_of_mem hy, hpy⟩
      · intro h
        rcases h with ⟨y, hy, hpy⟩
        rw [Finset.mem_insert] at hy
        rcases hy with rfl | hys
        · exact Or.inl hpy
        · exact Or.inr ⟨y, hys, hpy⟩

private lemma lcmInterval_ne_of_prime_in_Ioc {m n k p : ℕ}
    (hp : p.Prime) (hmem : p ∈ Finset.Ioc m (m + k)) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro heq
  have hpm : p ∣ Finset.lcmInterval m k := by
    unfold Finset.lcmInterval
    exact Finset.dvd_lcm hmem
  rw [heq] at hpm
  unfold Finset.lcmInterval at hpm
  have ⟨y, hy, hpy⟩ := (prime_dvd_finset_lcm_iff hp (Finset.Ioc n (n + k))).mp hpm
  rw [Finset.mem_Ioc] at hmem hy
  have hle : p ≤ y := Nat.le_of_dvd (by omega) hpy
  omega

private abbrev StripClosed (lo hi : ℕ) : Prop :=
  ∀ {m n k : ℕ}, lo ≤ m → m < hi → m ≤ 4 * k ^ 2 → n + k ≤ m →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

private abbrev S := StripClosed

private lemma close_chunk {lo hi : ℕ} (base d0 count code : ℕ)
    (h : (checkPacked base d0 count lo code && (endPacked base d0 count lo code == hi)) = true) :
    StripClosed lo hi := by
  have ⟨hchain, hlastb⟩ := bool_and_mp h
  have hlast : endPacked base d0 count lo code = hi := beq_iff_eq.mp hlastb
  intro m n k hlo hhi hm4k2 hnm
  obtain ⟨x, d, hstep, hxm, hmxd⟩ :=
    packed_ladder_sound base d0 count lo code hchain m hlo (by rw [hlast]; exact hhi)
  unfold deltaStep at hstep
  have hs12 := bool_and_mp hstep
  have hs1 := bool_and_mp hs12.1
  have hy_prime : (x + d).Prime := fast_prime_ge_32771_sound hs1.1
  have hd_pos : 0 < d := of_decide_eq_true hs1.2
  have hquad : 4 * (d - 1) ^ 2 < x := of_decide_eq_true hs12.2
  have hlt_sq : (d - 1) ^ 2 < k ^ 2 := by omega
  have hlt_k : d - 1 < k := by nlinarith
  have hy_le : x + d ≤ m + k := by omega
  exact lcmInterval_ne_of_prime_in_Ioc hy_prime (by rw [Finset.mem_Ioc]; exact ⟨hmxd, hy_le⟩) hnm

private lemma k {lo hi : ℕ} (b d0 c : ℕ)
    (h : (checkPacked b d0 80 lo c && (endPacked b d0 80 lo c == hi)) = true) :
    S lo hi :=
  close_chunk b d0 80 c h

private lemma mrg {a b c : ℕ} (h1 : S a b) (h2 : S b c) : S a c := by
  intro m n k ha hc hm4k2 hnm
  by_cases hb : m < b
  · exact h1 ha hb hm4k2 hnm
  · exact h2 (by omega) hc hm4k2 hnm

private lemma m8 {a b c d e f g h i : ℕ}
    (h1 : S a b) (h2 : S b c) (h3 : S c d) (h4 : S d e)
    (h5 : S e f) (h6 : S f g) (h7 : S g h) (h8 : S h i) : S a i :=
  mrg (mrg (mrg h1 h2) (mrg h3 h4)) (mrg (mrg h5 h6) (mrg h7 h8))

-- =============================================================================
-- SECTION 3: QUADRATIC STRIP CHUNKS [268435455, 1073750017) (821 CHUNKS)
-- =============================================================================

private lemma c1 : S 268435455 269090009 := k 46 8110 0x3b08d85db85681266cc9bcf0e9232d66b576d8ded195801fe0de0fbb3ca844fc5320a28fa8a1b2241ee8c30d311aed4d7a7bb16a2b5e2f8 (by decide +kernel)
private lemma c2 : S 269090009 269745349 := k 48 8118 0x57e301d73092d4de51ca9d13a9aa8ec0cd774bd1bd0be7bb76137450689d379ab82a024f72481c0e8568bd5e284fc5b788ec66bbb85a83e4 (by decide +kernel)
private lemma c3 : S 269745349 270401333 := k 48 8126 0x683f7c9147aefdb1c40247a24303be477b6fe5a258c60caa72dba2dc916e7520bc2365dfce91498632231458e77949d1ac32c5477b1bf839 (by decide +kernel)
private lemma c4 : S 270401333 271058107 := k 96 8042 0x6cb03458bff8d1dfd478f6366a40b1361f62cd20dcc17119bc1506f639ea6ef564c4b9b75dc3bfde2983398788a1c8688c3c29a3ebf8cd337c383c840cbadacef157 (by decide +kernel)
private lemma c5 : S 271058107 271716113 := k 36 8172 0x2fa9ec1a29d036f9cb45f34a08248d93f1ee2d9992025f3776977acde85557c0ce11b28eb232a1e38f40f5c0d3a07302e9fda0a3 (by decide +kernel)
private lemma c6 : S 271716113 272374429 := k 31 8190 0xcef7c7eec0a1fe80a003171345712d82d908c68f8ecf63d955eb0936b72df1dc96a0aa89f9e1ba2e1887c521338d5508696 (by decide +kernel)
private lemma c7 : S 272374429 273033659 := k 49 8166 0x1f00d90d57c9860809c4f269b363adc57e32c2712bc003cafff5fa4de343ef7b4f20eabd56eeca86cf70553e3dedf74fe47c5803c0d12a05f (by decide +kernel)
private lemma c8 : S 273033659 273693929 := k 41 8190 0x1713ab4fb39e09e1904fae5ec9e693110ac0c61bb257bae29e2e9c140939cf7ec61cb48dbfbbb0a1a08e843db0607f50a91ec6a9056f (by decide +kernel)
private lemma c9 : S 273693929 274354849 := k 48 8186 0x52ed38506a2168a22afb7bfd681e7127e3b7a93f0f7862cb60329336ebd3fdd044369eb5fd409bac06c78b05f24faf64f246485e671bb08a (by decide +kernel)
private lemma c10 : S 274354849 275016559 := k 46 8198 0x3af3dde7d44ca6cec196f0026e086f2f4ccfa6a64457629977997e647d182377c20a241847f082be205ffb333e60f23a093da14f9e446eb (by decide +kernel)
private lemma c11 : S 275016559 275678617 := k 62 8178 0x132c285daece61372377416651222e63449534f3eff2885f1ef37969215fcc8e62e2703363e1d6049792871a8a9560eb11baa8126a20cb60353b704d (by decide +kernel)
private lemma c12 : S 275678617 276341939 := k 29 8254 0x13a2a6f3b6239bf6ead2b32cbe4aa6b031ea6f935bd1d7839a47e56a5134a7f01a695627af445bb9655b44426562354899 (by decide +kernel)
private lemma c13 : S 276341939 277005913 := k 33 8258 0x9ef2922b0db58ee566c3d12042edfd93495aa801a3d4668db7c6a913205d92a25609e258baa578c2fb3835e067bcdf5610303 (by decide +kernel)
private lemma c14 : S 277005913 277670647 := k 56 8220 0x14faf26622cf86b9b8267e8972b37d611e19f38b17e57a423ad7220ff728435b00164e5eb70203cf2b768e30f0e937993d3eeaafb49de59ddda52 (by decide +kernel)
private lemma c15 : S 277670647 278336353 := k 35 8274 0x47db1445a3cdff1b98d84aa1f8e14f07045e356ae170247aa28db19373fd063ddcc5a59057264af6837e0ecc24ab7888cc2dccb (by decide +kernel)
private lemma c16 : S 278336353 279002887 := k 26 8298 0x8b3c86e45e8862b8ca90f55cd6c001af17b25ecf4ca2dc8e0acced4e2cbe005679213edf73b6a657eb520b08f0440 (by decide +kernel)
private lemma c17 : S 279002887 279669961 := k 51 8262 0x1c48dd7426b65ab701a680e944870d7b27d468c910225a357cdea8aac0d443c809dddc1c53462cc0d8adc3ef1d1c59521f9d13dd2c935eb671 (by decide +kernel)
private lemma c18 : S 279669961 280337801 := k 54 8264 0x1289b690302b84433d10263cfb27988f2b5a8e39d6c292dcdbe442ac3089d19ddb245e2bfb830897c2a32b1a44ffc0a81e578adf8b846e1409e7 (by decide +kernel)
private lemma c19 : S 280337801 281006741 := k 41 8302 0x181a29c38edf79c4e7b28021b50c7b1c27433302dfdd673a728c4ab7b83d3722243585fd6b99847e8206be76d80f15465f3ff0536d6e (by decide +kernel)
private lemma c20 : S 281006741 281676371 := k 36 8322 0x2fce21549c631b1ef705637c607465b9f988f2488f19bdb32bb256a3c7681390394509251afed8c918e9b03ccabdd9cdbadd193e (by decide +kernel)
private lemma c21 : S 281676371 282346969 := k 28 8346 0xa86428c4b63341ae15b2e050cfbf193a10acf2f041b185b49b2cfba743894d1e81ea54173ec9fddb9dcd9231491e1ea7 (by decide +kernel)
private lemma c22 : S 282346969 283018097 := k 55 8302 0x4202e0aabf1b687d198b63835dc7347d4e10b3f9d282c5b5aebbb39143ce29cb7b0359063b26d3ea71ac253072e492d149bb5404e63c63819c18 (by decide +kernel)
private lemma c23 : S 283018097 283690333 := k 32 8360 0xdfe3eb52bdd4f13d6119df3abc4ddbd6779dbaddd6297a7297ac3765e332b035c2ee96d6296ad2da74a78251f993a94d4732 (by decide +kernel)
private lemma c24 : S 283690333 284363333 := k 52 8328 0xba58e367d6ebd9d5bdf81c069cb955794746720f2c5a8958b48a04e9e9be9e3ea72040c40c6e1c0c71d8c47bdf66695090b0cc2643e5a4fce8 (by decide +kernel)
private lemma c25 : S 284363333 285036707 := k 57 8328 0x59e939eec425dad4cabd2e7f8e6255baecbe1865a1e14e00c375f3aa827253ff8f25b0b66873623665772640cfff2bc127789a432255d75519d0f (by decide +kernel)
private lemma c26 : S 285036707 285711203 := k 43 8366 0x3c8d5c2aa376ea4dbecbe7555826d7e719d0f3403972afefdf99dd8236c28d0fca7d3edfee4fa363b34c41bfa4887520b9d35a34651e4 (by decide +kernel)
private lemma c27 : S 285711203 286386367 := k 46 8372 0x35f23d6cd623765ecf0434e225e5ce3e760488228074103280272f6c7a23efe1af1a026ba58d9c3b992b940a779501f441958cfb31c6bad (by decide +kernel)
private lemma c28 : S 286386367 287062577 := k 25 8424 0x15b555d6a7edfd79674c58fb7b01c080ad95b20684956ddf8e6a72a488ba2da8c3d44c72e7739c4865d22c7ee7859 (by decide +kernel)
private lemma c29 : S 287062577 287739437 := k 45 8394 0x9b8aec7c0f87df1ffeb167937494f0d440478854107bc828a7013079a4c64984cb4ca01999773fa120856497ec7633dff5024887a1f4ae (by decide +kernel)
private lemma c30 : S 287739437 288416879 := k 34 8424 0x5a2331f6aff58769b7506408284c18cbe1816370ff9083a297263374049dd676be5f19b2b8c65c30c0bc280c5c5d5b4183cdec (by decide +kernel)
private lemma c31 : S 288416879 289095311 := k 38 8426 0xbca6d922fbf47c0a833c34ab85795c4cb94b71db51d76cdcfb8fc5eb4e575e5cc3c21dab036959d8e521c851d9300f1ebe5a8c72f (by decide +kernel)
private lemma c32 : S 289095311 289774811 := k 38 8438 0xd6752e4a949695fe475ef40e2e18cc82c8513eb695e96ca83fb613538d161ed05c5ec3551f9fb30779eccbfb930eb8eddfaf56051 (by decide +kernel)
private lemma c33 : S 289774811 290454683 := k 39 8446 0x51cc404303134c1398abdbcadd702560b720d3f09e8c9597b3e3b60b94ba4fe2c20ce2cc0c6ca58e33e5e547e23620a45c1570b97c (by decide +kernel)
private lemma c34 : S 290454683 291135563 := k 46 8440 0x3b0827fbef72a941da97afa25688ddb7fdbfdf9544af1ecfaf8dd829b6ed099bf79bda77dd33c068c0c312b2d83e3d7190a0ecf7bd1d2fd (by decide +kernel)
private lemma c35 : S 291135563 291817157 := k 35 8472 0x1b5c64f95104071204b955050b0c2670fe3de531a04166aa78b30df42ec03f908692aa1d32093a61a5b2ed05093fd1badc75dcd (by decide +kernel)
private lemma c36 : S 291817157 292499629 := k 47 8460 0x1432442fb6b4c3ce847cebf8cf06bd814341d0bc1912653d5c8688df28257c47f5b30018a2a155a01572cd04ec52795604273a11f1206f4e (by decide +kernel)
private lemma c37 : S 292499629 293182963 := k 46 8472 0x2cf667657ba0ce373db3828e0e826ad2dec10f09f9f6e9743967891caeb1f297587d5834b0d414931e31997dddcc57b34db81137b5d5dc7 (by decide +kernel)
private lemma c38 : S 293182963 293867059 := k 48 8476 0x6cac984c999aa24b26642b8560dae41871e80a26062ea7de18889b5687a933086484cfdc9e0256106ccc70812418f1d34be4941daf0ae8f5 (by decide +kernel)
private lemma c39 : S 293867059 294551837 := k 39 8504 0x5fe3b0c42a90f05cba830b45012dd8a358aacb15ca058aedba6810be081a473c86aa50adec542e8198a9ee73366cf4ffba589a8a73 (by decide +kernel)
private lemma c40 : S 294551837 295237601 := k 39 8514 0x6858d7b9e38dab3cb9e667a38f67357916f59d0114e635cdb0fa8e494e72aff4fbd43a988ef12978f387579194ab33466cb840f3dc (by decide +kernel)
private lemma c41 : S 295237601 295924127 := k 54 8494 0x13042cdd705997345e68143153037e2042e70654840cc141f250f154e4a3d5fea78cda6cd16393d33a24577b30d6efc3a3f55331a81404a256b7 (by decide +kernel)
private lemma c42 : S 295924127 296611181 := k 49 8514 0x2366af576cdf0b92fae11fec57aa099ee6a1b7bdf4aaeffc068fa859563c27e812710ee766b2cf53e9b779a2bc341e4bd81bb00476388ff97 (by decide +kernel)
private lemma c43 : S 296611181 297299161 := k 31 8560 0xceef651160c6e5360d16cadfb9396efe45258802d6584b81f858af282cd9b6538362861dbe2baed37ae9be26450fab75d9a (by decide +kernel)
private lemma c44 : S 297299161 297988049 := k 47 8538 0x12dc2ac2b2ce5abdbc4818e820ad6489e7311af721ac5b63cf3ac8a7c98d2ec4fbf6da9bb031eb809dc3cb4c4631f15ee2bf2da5f38a2a0c (by decide +kernel)
private lemma c45 : S 297988049 298677761 := k 27 8588 0x13cb21483862568119ce16ab91e01847d536a6cd13930da82690f86d0a084a105576d530fa6057ac67569f52a3745d2e (by decide +kernel)
private lemma c46 : S 298677761 299368133 := k 53 8546 0x3fa6059a5f11b36380acd051ae21f72d724adaace51bf34de55988db0ec3317328c0ba38d2a81cd6fda6117c072e0ad853e6b5a36822b68b972 (by decide +kernel)
private lemma c47 : S 299368133 300059437 := k 42 8576 0x92561be10272d219037b4743389a115a258e1eeb6e6be3d17d22b532e9203433121a31c3a5767f86caaa242c2a91c42e44f25d13afac (by decide +kernel)
private lemma c48 : S 300059437 300751279 := k 38 8596 0x6a848e006cbb38c1c3596cd1539417ad0111668b9fb308543b3981dbe85da0cb42e1eb5a742b6e5a8ca58dff08fa0ee24ce01bf0b (by decide +kernel)
private lemma c49 : S 300751279 301444261 := k 41 8598 0x15f150b6fba602f59eaf28ff5bbffcfee35df6c20d0935c18e9ffc4a965b25b799b7b77b39a32a8b9651defd0b552a726ecec2b3b1db (by decide +kernel)
private lemma c50 : S 301444261 302138101 := k 38 8616 0xcb0668320059d34e360edeabb54ee7d63aa147b8e7973d2bd042e232da0eb348597e0ecb7c64871a6d5ef239e8d3f5650de34e2a6 (by decide +kernel)
private lemma c51 : S 302138101 302832449 := k 36 8630 0x2ec531c478dfc5f05642863e1289c415d8d1376f6337b9a531b5846024c85b3d8a803d4833da3801405c9811c18c6ee518e98bde (by decide +kernel)
private lemma c52 : S 302832449 303527327 := k 54 8600 0x13993af14593ab185464f2541d943ad8240f7b8ffb05e0f73467faf8952cb0597278b57b163bdcd8411cbc2c3c84d57505a3942692c0b653e851 (by decide +kernel)
private lemma c53 : S 303527327 304223329 := k 45 8628 0x7d446f18b0ea6691c17c7f89497313224074b0f148768fed1a6c1bd831a7dd33c29dab9a3ea67723be51fcad8271a9aaff994a8ffe1a25 (by decide +kernel)
private lemma c54 : S 304223329 304919917 := k 38 8656 0xc02c8bf5295aa2f09c350f8ac20718255e2c6f62e2e8f50d4a94eb691a18b7a79933ecb339a40fc6367f6e0c9ab5c37f8a011c40e (by decide +kernel)
private lemma c55 : S 304919917 305617541 := k 36 8670 0x25742ec12a2cc3d192f2c8790c1e47a146ef76add884c73d502316e56f03479f67fc2b84076d565e5608ffbddf7880784ff3c5c3 (by decide +kernel)
private lemma c56 : S 305617541 306316273 := k 49 8654 0x24243750c76574567849215e265dd9a81f82a331210a0445b109702a4b956c17590024150586dca070b2b26145433f4dc2409c03621f44fa6 (by decide +kernel)
private lemma c57 : S 306316273 307015651 := k 41 8680 0x181abbfd9561e8af4548e8615842767faede1ba405049d07473b567beac7b8592e84aa264774827d1dcc75c5c33603c2d922b42a1a89 (by decide +kernel)
private lemma c58 : S 307015651 307715483 := k 70 8632 0x4ebcdf47763dccd878e962992116f403a7b81eee2a20e772e1cbfba12ef42502f1d152a5ccf99b507cd083f7ae7c2d16deba2e65cc9a35e2e9655438e37 (by decide +kernel)
private lemma c59 : S 307715483 308416139 := k 49 8682 0x21ab5397ebf8aee16166e531de07796dbc28941bcb465321f10e81d36a9b757f630071f341522986a820ba2394ac443cfcc34d2c05967ac18 (by decide +kernel)
private lemma c60 : S 308416139 309118009 := k 33 8726 0xb97c3decdb266dc8ec92cac319d0c8bf7afa3514a262e6b4595d1ab16eb1dae898d9246803b80998065ead5087364df1514c7 (by decide +kernel)
private lemma c61 : S 309118009 309820229 := k 32 8736 0xd7e5beb271527dd4e77dacfd1e68f8c7779c2f138e695973d8f259ebd7984c53945b1a8771bcf49a4e0f4a83958f2fc4c72b (by decide +kernel)
private lemma c62 : S 309820229 310523663 := k 43 8726 0x4139a7906defe74f5cb9a46d1da8d7ebc264167024f3eec6e98cf8843c2e79d9e357a47775d76aa634690b20190c980b4991b5769ca0d (by decide +kernel)
private lemma c63 : S 310523663 311227447 := k 77 8668 0x256c7d9dfc262df7acf778465221dd188f156f67552ba4d7ff83449f4d3bd478c131f494356f6922d012d2b68c21f75973f7787bd87ea7a14747448f6181c0 (by decide +kernel)
private lemma c64 : S 311227447 311932529 := k 33 8766 0xbabbe092478bc3d5b6a8e9dd9c3df618985eb0b753e255e73fb2dff0b3a43a1d192b2f014e6a4de7554ffde5ac5de057b980d (by decide +kernel)
private lemma c65 : S 311932529 312638047 := k 50 8740 0x823755f6b1cc573ca6c1f5f5282bd12c104be1ead3fb41b288b269b3273a159410009bbee9818d03e9dea3c4a709ff6753ae2d60f87243b36 (by decide +kernel)
private lemma c66 : S 312638047 313344359 := k 39 8772 0x6075b659437e98f63271a17fd83e0150fe96674e954f4a27e354fb2445edcde8f595a4da64c31b54236cada67a085d720fe23db80e (by decide +kernel)
private lemma c67 : S 313344359 314051629 := k 29 8804 0x144f40e94778d1ebe4e5ea589cda7dd2ef5bb7dfc803cc59773ad2ea8f9556d7356b681dd2c2c281be76c649583b2aa80b (by decide +kernel)
private lemma c68 : S 314051629 314759609 := k 70 8732 0x48e7a67928b1114d1eb50a946ec0f97a15bfdacb676c9a4c6a72025812bf9323a0f8d9f08791ee24f9ec1ad23b7d613ac7738a8fe16c90e97319a6071e9 (by decide +kernel)
private lemma c69 : S 314759609 315468281 := k 53 8776 0x4b168b524e869cade0a8babe712d7bd2f4d76fd19e6994de8db8fddc14837e8bd781173a0ae64000034c69683bcee0fd9b69936cfa549030ff4 (by decide +kernel)
private lemma c70 : S 315468281 316177669 := k 39 8814 0x6ea18f32a7368b5bbd954ac110dcb821b5622b5b94e52f95129030c58963b05b801216510ead2228409e2448c195d50959f7d926d6 (by decide +kernel)
private lemma c71 : S 316177669 316888127 := k 41 8820 0x1713bdbf8b6acc9fc45c52908f677b47fd868b2d7961ffbde69260a7384782dcdfa3969dafcfa157815d8ecc3d98a3fa0b13448d57d5 (by decide +kernel)
private lemma c72 : S 316888127 317599283 := k 39 8834 0x7168515e2ced317b6a8396214c40d2da9b7f0d99f0c1819e20e67222f56bad4f55663ed1ffb7ceadf42c43fb935f62aefe9e6dc7ba (by decide +kernel)
private lemma c73 : S 317599283 318310999 := k 37 8848 0xe8604153c3d0c9c13f30d59117e4d6f15a891b6334cef15aedc17d88937a80bc8a7e6e4f09138e5f7bf9245be247f89902b484aa (by decide +kernel)
private lemma c74 : S 318310999 319023703 := k 57 8816 0x5f1133064a427e56e8ebd5f31ef879977517b8064eee24c258d153c175449e30cfe752a3f5d9679e1d1d4aa87502479b677f5aa660cac83bbf748 (by decide +kernel)
private lemma c75 : S 319023703 319737059 := k 67 8808 0x22e553cc45dcb1fe98c6a9d5d85a8849303d4dda03ae16ec641393f860fe748f9d4349ec89708357bd073e08edc825f5d68900c08e5d44aafc73e88330 (by decide +kernel)
private lemma c76 : S 319737059 320451679 := k 26 8898 0xe749f96338cf3ca73ee159c69d4c8c85afa5a05c63aa0e480bb646edd3104a735a9c3ad3a5eac3b9ebab4ee39187aa (by decide +kernel)
private lemma c77 : S 320451679 321166829 := k 43 8876 0x3dc69b4ac29a9f5de69611d181c1e5477a8639483d2696a84244a0a3017ee6ddbe4f06dcdd2436c8f5e3053e0ea3d26bd35193096a9af (by decide +kernel)
private lemma c78 : S 321166829 321882653 := k 49 8874 0x21e23e0690c7cd8db9913b201acc4948ca599718276e21e2594b5f89f96fcaccf942ab1069673b7d61b15850403df0020e8489c3e4a4d6a78 (by decide +kernel)
private lemma c79 : S 321882653 322599491 := k 42 8898 0x79818d94a1954c0bc8647a3e668ad79c98ee14b1795dac89e129078ef02b582435931e58f2b20fed3c5f72e31bf6710b6dff39566fee (by decide +kernel)
private lemma c80 : S 322599491 323316979 := k 40 8910 0x31b7d550bb144f007d22ea36080d8d244cca0b432e6d46e611c3d524b8a5b21ea3a7c66ada43359f119aa79913ac52dfd0bc33dd6da (by decide +kernel)
private lemma c81 : S 323316979 324035407 := k 46 8910 0x385af61370fde889c6fdc3cef50f60524de0606fd704ef729e431fa0fb611c0e47a032a183d6b2ae5f47244ef20f286f9edf05877dda674 (by decide +kernel)
private lemma c82 : S 324035407 324754679 := k 33 8946 0x16179f05a5030ee2347902be490e19a4890513ef25a44ee18d7683ff2516bf0edcd099b77ea3a7f7bfe54a73fac6eef2e7704 (by decide +kernel)
private lemma c83 : S 324754679 325474703 := k 51 8920 0x330bd6a5617aba77ec67c245e1b935d561e9ad192db211b0c73b76b1b205afbbb51df0f8faedb33b9ec4b4579966a073c457b3808afda55908 (by decide +kernel)
private lemma c84 : S 325474703 326195537 := k 68 8896 0x7fbb32cded968456336676ce965310431bf1fb915afd550b93fa9fd2d9016f7a8c333672582bb8b1032956c9c88ebaa08451c53d3bbda7857e7be4886d (by decide +kernel)
private lemma c85 : S 326195537 326917069 := k 66 8910 0xb0026a9aa076aeb2d96e3ebbdee9d597d77521d4a12ba8c4842da12d452c491bd409496305c339cb6b0c828028ef71fe83906756db729e07e68db4d1e (by decide +kernel)
private lemma c86 : S 326917069 327639391 := k 53 8946 0x428390cc23c19108c4c5c65b464c1c42bb2ee38a2321e847ac6e7015bdb5cbe66187d496d2904c20bd15548309ad5c4841110bc683a838f0ef1 (by decide +kernel)
private lemma c87 : S 327639391 328362449 := k 58 8946 0x14fd68790b2019ded1e07af4fdb9146a1b17f0763ec79fa04b170aed3630bf67549184612537d08f98fb8a41afbd840bad207feddc8924e1f565c9 (by decide +kernel)
private lemma c88 : S 328362449 329086217 := k 43 8982 0x3a82994c64f9e637454f5e67200369756fe7e3a81a28be6005ef669ec829f49e3f61d6fc7b4c524d665fc6685c5afdc46b13c89ad6080 (by decide +kernel)
private lemma c89 : S 329086217 329811109 := k 44 8994 0x16b21b433108edfcda5d261963e850f2cd698c7a7258ae0d5ff7a71bfbf9ba0f4e8537f25c019c33779d66103456bf1cba55e5492c952e (by decide +kernel)
private lemma c90 : S 329811109 330536671 := k 41 9010 0x17fd00b6b65c44a55349d970dbea9bd7d8e8c7e31dd1ac7aba0ba8bedaad8562cdb71dc30ad335e5eb7ea2c202232adae9f5ca350f35 (by decide +kernel)
private lemma c91 : S 330536671 331263059 := k 45 9010 0x85a31ae005f2d601403cc19dedc627746f10d22d96bb3340e086136c60eed9f0b77e13ac5943d687bff45084dbee99e70ff4354e18ba5e (by decide +kernel)
private lemma c92 : S 331263059 331990103 := k 42 9028 0x8ad3fae1017538e7675f8bb0c7059b6e10b4bdc814e963d977eec847a7d24c920015903e48512b0f2cebdc7b2d3ed432466000ddb207 (by decide +kernel)
private lemma c93 : S 331990103 332717981 := k 44 9034 0x1ae6932349abaec9ef1a1a78d215a034f5b854b5e851b9c246ce48d1048ab2a7d4c0db36963d507de49486115353193ae7d70656fbe498 (by decide +kernel)
private lemma c94 : S 332717981 333446693 := k 41 9050 0x1721a93d5dcc17da2fc980781776cee8f1ffd84a9acca5a171d6cb15a7bf3d9b6acb58d074a0f0085c90f9893101bc5b098b48a7cb0c (by decide +kernel)
private lemma c95 : S 333446693 334176257 := k 44 9054 0x10e8b9b477b2a073ba2dfe6c2c0c0dec944e4c446ff8bddae366bfb73f54f8257834bd8081b672c16c91015a03a6f54a5495c57af91425 (by decide +kernel)
private lemma c96 : S 334176257 334906633 := k 51 9050 0x21b969858994e16724cc1116f331576aa2ec683f6364fe4e5797be208239bbbcc0543010008a646a82e8e171d8afa8b337901324cbaf53f78a (by decide +kernel)
private lemma c97 : S 334906633 335637791 := k 60 9042 0x15662d2fa79c8b8565aa39fa06292a27aa350b37c0a856b71dd7aac2b57881bc6465d31d950c4d5c15904d074ed82eca348573eec9eb8d6901f34a8 (by decide +kernel)
private lemma c98 : S 335637791 336369613 := k 52 9066 0xc92f3b22fc73d73b1a0b1d75ae84ffe7436c337092e7239a488131431601dd0eeb5697c4da5eb76610c11ca829416b78b7bac1565a0e708761 (by decide +kernel)
private lemma c99 : S 336369613 337102457 := k 37 9106 0x19720a497cd3bb7bda1affa94632ddce0942cb70db479553da7f32f651cb590ff4918ea9ec9ecd279535e844534e4bac8b8bf8902 (by decide +kernel)
private lemma c100 : S 337102457 337835989 := k 38 9116 0xcc24c5823b9267c80bc614e6c32ebb619a425186ac3b7970fa2a5de4a90b1962a23f9e46bd6bee890a83222d9ea50d4d6340dde46 (by decide +kernel)
private lemma c101 : S 337835989 338570299 := k 52 9098 0x100d849e207f42f7e1f68d94ab3941244a6f9d96d3a543d45813096a31da07efcdbaf60b4216358621cd63ef89c8269ad8f634412be16617331 (by decide +kernel)
private lemma c102 : S 338570299 339305257 := k 46 9118 0x31ca83c94a677488e45740e279410d57063d6a6273d5d9d57ce69e335e2cdf3d797e5bd635d3ea5b92a7ef3781c4d60c7a630ea155d8b9b (by decide +kernel)
private lemma c103 : S 339305257 340041173 := k 38 9144 0xdd7fb4c1e5473e608066639ca1a743c2cbe77918ac1d52a703fb19334f64440d1840e670ae21d18f3e45bf986c07eab0ea1f8c334 (by decide +kernel)
private lemma c104 : S 340041173 340777669 := k 45 9142 0x46b5f9bebb95d4e651b82cd253361307e5f536d3eaa3c08e7d98c00348a709b5673c0f8af4192d946ee296c311bcf2a85b5e869641b05c (by decide +kernel)
private lemma c105 : S 340777669 341515169 := k 55 9132 0x54483cb51b7b5418298177d830be49d764d84d048bdeb8244fcc6c92fc13ce9b3bfd156e3603f08d1a780369242289a7bc9c699035e3698b649a (by decide +kernel)
private lemma c106 : S 341515169 342253451 := k 52 9146 0xd154026b5a7404b18842e599be4e273085ada2f1f42dc0e979b57aff0653552b927d8dbe207cfbf36a838efc81b073a13dbf6fa04141799003 (by decide +kernel)
private lemma c107 : S 342253451 342992567 := k 40 9180 0x2c4121819228d129e052318810d9d9a7fffc31e8bbc35c43fcb5a74a754a8e1fce86958fd82b7c89d6f77b952172cad29d24e900b92 (by decide +kernel)
private lemma c108 : S 342992567 343732633 := k 31 9210 0x1413f9524fa9c500c6833abcfa0bcf76cf55f127a603f83dfdf016ea734c89f0d9c4fd270ffe58f0f9a309cb91d57d69ef1b (by decide +kernel)
private lemma c109 : S 343732633 344473201 := k 47 9184 0xfc4c9b0de315ff9cbacf8e56afdb081452066b245cdd1f66504be3aa2b8a7a78a02d2b389756fee2a7bc396c023d06247404124ec1ca264 (by decide +kernel)
private lemma c110 : S 344473201 345214501 := k 70 9150 0x2c0d8318ba0f378cf8630664988b7bf69358b5e6e5b1fa0f1863505c163544032d1b960eeb39e8fb2c94235f0f21661856e95ab1a6cb009a65774067a0c (by decide +kernel)
private lemma c111 : S 345214501 345956719 := k 67 9168 0x25cd921b9e5b264252c6e46bbfdfa86317fcb92084351a6340808afdafae3a048f09198f6f262b4ecd16646af2d08d4de1823a31da64f8edb2e4fc60a7 (by decide +kernel)
private lemma c112 : S 345956719 346699937 := k 45 9222 0xa2dc91e2231a899069c21b040781dcb102e1875a74ba9293b6e8ec9b72ca30c7d27242db56e67bf8214fb01013e1d27fa0bc7bf6ad984d (by decide +kernel)
private lemma c113 : S 346699937 347443927 := k 41 9238 0xbdc6261af7e35a630c687d4c9f931a15bed0038a3045b54441894cd6df8ae56f8e015e7bac341707dac1b5cdfe57795357d8ebc7f9b (by decide +kernel)
private lemma c114 : S 347443927 348188707 := k 42 9248 0x776ce1b3e968a065f596d822ff0f9a3628ee2eeeae100023ea203f84f127e3acbe79adb8547c8cbe9512ed3a0cc0749782a7b5737b34 (by decide +kernel)
private lemma c115 : S 348188707 348934603 := k 30 9282 0x158ac41d6b1168968e7cc0735e0af390b2722eda5ca2eb81bdab2076e72baf3c40ab977db11ffc47f655940463a05ca8888 (by decide +kernel)
private lemma c116 : S 348934603 349680907 := k 36 9280 0x2e80909aad1110deddf6656d92a9fc409da418378e08e6ca2079cadf74aa2bec510d3c3679c73ebba973c056e86b23e753dff932 (by decide +kernel)
private lemma c117 : S 349680907 350427893 := k 38 9286 0xe3ba4e902d845f4b2f88222bc9e24f4e47bec2785c2e13fdf28c8fb90fd65f723265c12a21c547410e18aa006310999fda80c2b14 (by decide +kernel)
private lemma c118 : S 350427893 351175789 := k 39 9294 0x6ea1ba53b04bb1517b41bdae77a174eb22d1cd226b657bcc3bb2f79a9e112cf017f7ed27756e32036925b4ceb10a69a116b2caf24a (by decide +kernel)
private lemma c119 : S 351175789 351924107 := k 71 9240 0xea80be2bdba4b3b3e088f20e4337cfd516024b2ccf7806043b9a382b82a4acaa5e1a6b8ac8fe8406754e479570de72cae14dfc7d8616a966b672a79eebd (by decide +kernel)
private lemma c120 : S 351924107 352673707 := k 32 9326 0xa4a3c8ef5fd7ada46b7a8ff77beadbbea31ec37696452845da015ddbf78cd16ddbef94a6f5cad392d467bd6ad5bbadbcdf77 (by decide +kernel)
private lemma c121 : S 352673707 353424079 := k 51 9300 0x32054a60e81257a72da184faa5a6166e744a5721f415b7b6ab25949aa642d84654f0201aec6753380a43cd098ee9cda09abcb48196c7ffa746 (by decide +kernel)
private lemma c122 : S 353424079 354175223 := k 29 9352 0xcf09ad77fdfb56fed422d2ae010f6b576516d879084ce56fa77ce860004c1bd4d38d5c326d1797bff48fc91d0c6137a58 (by decide +kernel)
private lemma c123 : S 354175223 354927383 := k 38 9346 0xe317b360ee663539d09edb137f1503d911e99332dfb689f43713af8709762a7b95b3dfddb0f829d7f11e8e816afd67b0756371d43 (by decide +kernel)
private lemma c124 : S 354927383 355679783 := k 37 9354 0x13b7ced09ada83a1d9801a86221da1bd19f5b8d9bd08f3dab4370832ae3f5bbe3b5467af41ab78369cb0685fba5914522642fdbb0 (by decide +kernel)
private lemma c125 : S 355679783 356433361 := k 52 9338 0xf6b320e559491d75fc6822f7287adbe6cd0099077bea33ad815b983d58da0369260d7c6d3c3b52772fa64893fd77403c309d2e305a69b7ae40 (by decide +kernel)
private lemma c126 : S 356433361 357187681 := k 31 9390 0x102d9d7785350605411bf4f4cf31205dc0516ab4a7cbaad44a100628d91f2af5bf1760bf3d2617b0e55dee10a5eac5ae36ea (by decide +kernel)
private lemma c127 : S 357187681 357942749 := k 40 9380 0x22c7a6d507257a9fd56083b0189765f3dd4ee81dd24ecba4efc1bef50135896e71147a21bd52e27e226babe56a2ca638c41d845b755 (by decide +kernel)
private lemma c128 : S 357942749 358698539 := k 56 9360 0xd4d500dd441ae61fad5601bb0665cc31bd7c2ce7e51fcac17770e6707e28a6d3054fe16546ec1aacb42b4e312aac9f3e4b6b8362f86d7586b086 (by decide +kernel)
private lemma c129 : S 358698539 359455177 := k 39 9402 0x6ec28c134ad88684b70505ba69bd5ab204e4c3a3afed7139028a2f09654968812ee4f5bd4219fa4235a26f93a9ceac3cab3a4d6f59 (by decide +kernel)
private lemma c130 : S 359455177 360212639 := k 52 9388 0xfa4a02df580e6d209a537dc3531f1f9684b53cbf62d17eaaa7851f3a7afc4cef759d58a6751c0020d68dcc64936085e400310d9afd26be23c0 (by decide +kernel)
private lemma c131 : S 360212639 360971041 := k 33 9434 0xb00f32bb541088fb62962c8daac9f01cc2edb4853c1a43c8c210e2b98b4bdd6e128f0a1294d65ae01b59f524afd3a66230111 (by decide +kernel)
private lemma c132 : S 360971041 361729769 := k 52 9408 0xb47dd6c2d57a72d0814eb87671440ad85e6275e2917fdbab407ad3f1c6bc640caac2da504d95b9adffe9aee2cd695e778a8f30c7851b257b47 (by decide +kernel)
private lemma c133 : S 361729769 362489783 := k 27 9468 0x789cde39eeaa34fa0ce81e426c330775c74e5ec04d87372ad750a74334936eabc0342367e970d39f1416c2946dfb2c1 (by decide +kernel)
private lemma c134 : S 362489783 363250387 := k 65 9402 0x367509a4e85c67b554ef802aec7a73dedf9ec8498779b368a1d29326edc1168c28b2688e308bdfd0d716dad4ac4d6f3b1117060f8bb253574a999033e (by decide +kernel)
private lemma c135 : S 363250387 364011881 := k 40 9462 0x3093a0699929acff6f3d68d8ae0ec5dc5a6fed7c32666f1274270a5ed9ee2538c933b8b8f21b69c93daca8c4b0601d5158b57b1556e (by decide +kernel)
private lemma c136 : S 364011881 364774169 := k 46 9458 0x395cbbc1c89a1ee4ffbd5be09686becaaaf831617465bdb14d9e5573170145ede6cb2290a6d9df0196505015090a2d0356917b7ad220043 (by decide +kernel)
private lemma c137 : S 364774169 365537387 := k 29 9502 0x17cd50a899d57e868532921a32fa75ae301b65ea0d8cf0a328fe67b3b321f880e66e449a7ac5ab0616be776953da48bb71 (by decide +kernel)
private lemma c138 : S 365537387 366301007 := k 41 9490 0x1418b88db09790c1c63c61331a4100ef1cea9c15391d4c988dff6c773ced30eb6413c7ea17d868f153fc27880e43a3e38ea8e4ea4be2 (by decide +kernel)
private lemma c139 : S 366301007 367065631 := k 32 9516 0xacb78acabfd6dfb4fb73d8053f7ab2c7abef5717c7bd3a6337af3584a6b0d828c34d06b5e7862e7acd27b76f3ba6edb7bb19 (by decide +kernel)
private lemma c140 : S 367065631 367830979 := k 37 9516 0x1870886ddbde416ba5d0deb43409f7a47326281ba20eec5b4c1ce4e66054db8718eb40fa4dfad70c5a066d4339b67280d00ab1106 (by decide +kernel)
private lemma c141 : S 367830979 368597101 := k 40 9520 0x33199b9bcc27557d5ff79e14fa22c18aa804c3b606eea58b816fc317c9b81c70ad4237d00f48b7ed39d0466d160c26310be60ec7d69 (by decide +kernel)
private lemma c142 : S 368597101 369364241 := k 33 9546 0x8e17a3e9926d0570f6fe19d09aa893ec7e1f7773ac87a930172bf5ffa78108f11a0212157ee8b25c18febc2ef07e0f31df742 (by decide +kernel)
private lemma c143 : S 369364241 370131911 := k 38 9544 0xcb56dfd8fc69a17b174b2e76a30d4c6b4f01a67eed9a03efee4de3deabe0a60acccb66f48e7e596b634b7499760e3b14d655e90bb (by decide +kernel)
private lemma c144 : S 370131911 370900657 := k 51 9528 0x21834b8c30265acee9efc51c74fb9e2a8657507e574620a81c1c2719158d5a6df6e3287e785b64e3844aad6942e52d15289a87b69a67c9ec65 (by decide +kernel)
private lemma c145 : S 370900657 371670241 := k 59 9522 0x488427ca60b0dbb7fb1d4d2d98eaecdf8d084542c65cab46fc6ca2b1b6aa390ad87bbfc25bb55f1148fd2e7cae1f13e893478deb3593a3f7a4be6c (by decide +kernel)
private lemma c146 : S 371670241 372440611 := k 36 9580 0x2aeef14bb46660645eca823a6eb7c4317ba45109ce993fd9117df0dde3c230365893971f314522f0676127108214c759b0dc8b8c (by decide +kernel)
private lemma c147 : S 372440611 373211567 := k 32 9594 0x956ece6be2f37bf65fd8de1951831bdb32e7cf72eefdc92f3bf7b1bf7776069bddcebdcb35cc45b5af4d9d48dbb3e55dddfb (by decide +kernel)
private lemma c148 : S 373211567 373983373 := k 80 9510 0x33ef302d23844306aa1021593476d4c1d41254b3fa0f04953868499acb492298f3a19f185020dfa67a35e954c1cccc9a92bffe588622b28abc3b5ff0b17e9aa (by decide +kernel)
private lemma c149 : S 373983373 374756033 := k 38 9606 0x7e1c33fd280ce1235416104a7b6632ca58ca22899c50b13b5a6671c638a3c7bd7507088f92cfb953d019af6b58d469f35a697767b (by decide +kernel)
private lemma c150 : S 374756033 375529633 := k 35 9620 0x3e35f5dea6727e6110db3922d1bab733dfc1bb817187d398c31e5f714d92ee3ace4500bcd74c082a216829be4b881950c20bfb0 (by decide +kernel)
private lemma c151 : S 375529633 376303957 := k 46 9608 0x2e22b7c2aceb7855a5c00bbe95c5f5e3f6befd144066dbcfe64609851bebd816e1af2080073987b28f24aab2d81abcec58eae2a39c1e51b (by decide +kernel)
private lemma c152 : S 376303957 377079127 := k 52 9606 0x106014742f788128e1f4b2703741189edb47cf171876a7b6c97824e1a6e7704bfbb4c6df051ef0b448fd8d23d13ccde651cc2de50df308e2a3b (by decide +kernel)
private lemma c153 : S 377079127 377854909 := k 46 9630 0x3ad791e41cfe5be8f562182730d2f4619f1d9b9009224c65023b68626a90499ba4a2f2d4cfdc67c80175bc9bc0313bba6b0dbef94ed4b5f (by decide +kernel)
private lemma c154 : S 377854909 378631273 := k 46 9638 0x35c0a3e9f01a37a7cdd7c258d45f32200cf50e39a7e8d100ccd79cf4ec79698940c3dc44c20628ab6e27e45ee235a2a48326c09ce37c3c1 (by decide +kernel)
private lemma c155 : S 378631273 379408657 := k 53 9634 0x4828a551852f22ec692487a85c22bf24eee187285abc1fdc9067407b0b5169177d1abfa8efdf3d3650f718132cc6f67005fef30464f8206c03c (by decide +kernel)
private lemma c156 : S 379408657 380186717 := k 45 9658 0x7e2b2e321c3bb1af46026a056e031edcb39ba044903bbcb2c25aa047241d2e0f9d2ae0432f5644beabddc5c551833e0047fca69bd0892e (by decide +kernel)
private lemma c157 : S 380186717 380965649 := k 53 9654 0x49226f6b5f99dceee1e80a83fabf48a804ac06ddbe5073ab0b8ac6801a34b51bc484160356821c802856b67f7c4f35e18b0ef61e5711ba1c8ce (by decide +kernel)
private lemma c158 : S 380965649 381745733 := k 31 9708 0x138a5a37ba1b9cdccad673ab9f299d94359e7ceaae7062913e5f1009e0af4d72d77f2f42f7a777a0f80de527db6305131afe (by decide +kernel)
private lemma c159 : S 381745733 382526533 := k 51 9678 0x33114c6649722cdd4d855bf75427eccdfaf6767e31c63e8d2919ab92cfd61bf89de66b5261dcccbdc5ee93c8409748d068310667024d56fb46 (by decide +kernel)
private lemma c160 : S 382526533 383307851 := k 41 9706 0xd836f16c835ce6631487e5b5463ec8f675b07a0b892700431cdbb2466c7c247671d11a195403908a8d779c833466fe31c2b53e70ac3 (by decide +kernel)
private lemma c161 : S 383307851 384089683 := k 48 9704 0x594e2993be3fb9d5e9a6914d0fec6a03ceadff3ba410420c116f096c4badeedf6965572a8cef7108bd0819bc2da8861bdd6a018f234b9727 (by decide +kernel)
private lemma c162 : S 384089683 384872711 := k 60 9690 0x12b90c6357e58c21fceb152431814a45ec6d52561e805ef61c872f57f8eab69de763230261aab4bdef17dbd7f65f8ab73cc1d4874a56eef29b1b74e (by decide +kernel)
private lemma c163 : S 384872711 385656149 := k 67 9686 0x208e74b045bd9530a4fc2f9b3ce952af418c76213fa41897ea39dd6bb9956d0709d1050b69ab9b16926db0716c44e47c1568ef5233e0124f05761cfd31 (by decide +kernel)
private lemma c164 : S 385656149 386440763 := k 33 9764 0xb449c2903746fff26859d95f12af453c858a5c91e40053d08be9b867f598ab32e3e6472df1034b741fa31a95876a834198253 (by decide +kernel)
private lemma c165 : S 386440763 387226057 := k 49 9740 0x236e91a893379f22d831f7a174716d21180fb34559780659ef8f267ca6ab1e6a660ca627a3b0c8b0fba37319343ad0d5cb52dc0a70e24ba37 (by decide +kernel)
private lemma c166 : S 387226057 388012367 := k 49 9750 0x236e192d2500b698923b916c25e5dc9fe4b41f38a03586731bfbad53b505469b9fd645aec69bd006f953c0786edd2bfa75942688c41363563 (by decide +kernel)
private lemma c167 : S 388012367 388799531 := k 35 9790 0x32cf64eeec46484d74c30e2202caa5fbf64e464b28834437f0e5edcc246ad54a24b432bc5ff4642eb392c29435e1a46f74807e6 (by decide +kernel)
private lemma c168 : S 388799531 389587337 := k 36 9798 0x3040c29521f3ed8b778eaf2f083188386993e8a86ebea89c07a6a2beeffb277a0826f6b18784425ab19c0520f03a7c9291f5d3f1 (by decide +kernel)
private lemma c169 : S 389587337 390375737 := k 52 9776 0xaeb632d2c2defe9067955909c9a89e332fe5fc60c37a5f9de986d1485e306c6ab0e266eaf76bdb5ead2564a5090992ee00d6847525a5032438 (by decide +kernel)
private lemma c170 : S 390375737 391165153 := k 49 9792 0x228ef111c7356be27ca317a43a8361f6b47987a4ac27e4c3ca15d9385e47862000ba63bfc9a751287a1bd763bf1bf53510dca7484ebee0dd4 (by decide +kernel)
private lemma c171 : S 391165153 391955149 := k 42 9814 0x6ab8e60cdef0a7f87248cb55a246383d2fe7ea6a126d33eac8d54be3b82d11c2d74fa9a1c92555d518a6574f4f14780588a3b4a2c56b (by decide +kernel)
private lemma c172 : S 391955149 392746213 := k 30 9850 0x11b5f6c315da4c2b3bf4654a6402f47a87c52d890914feb9265b4b6d65dba0bdaa12ec46092e75446139ada75d0a153bae7 (by decide +kernel)
private lemma c173 : S 392746213 393538199 := k 38 9842 0x9bfb9df69db56eec8cfb0c4c370a1f13e33ac86c12ebe5b7c1b309fe02c607ec458b8fda4da73c74cab4d31c7b140111da4dd6dbb (by decide +kernel)
private lemma c174 : S 393538199 394330877 := k 42 9846 0x9300a18504d19a8eec2814adf288ee8c421d7202394024d42198fc532f3b35fd05b5f2064d06335f4ca348e41e42e23b0f6fdd9aae7c (by decide +kernel)
private lemma c175 : S 394330877 395124371 := k 38 9864 0xc8a4501662e886e05edd8c1bade5ad948f82df3b234642400bcbfeb509bf329b1158929499cddde2324fd33e4606a5f6bbad185b0 (by decide +kernel)
private lemma c176 : S 395124371 395918597 := k 55 9840 0x5950327b5ebe31153b9422eac76d01af729e8547a9916da049a583db57081bef9bd8ae8808736e426cf56c964bde9ca4e954d93871abcfe8b887 (by decide +kernel)
private lemma c177 : S 395918597 396713567 := k 36 9888 0x2d8b20859f5a9c6cd725d929c20765e5b9bd87dad91d4f67e630140e77d87d8adf717bb496242e738fdfa45638969ba55a8bf983 (by decide +kernel)
private lemma c178 : S 396713567 397509499 := k 42 9884 0x9ed51444a00cf1ccfa7926126f7c6c9498142d7326a0d0a66d26c07a480bb6a0a17e0145157a0179c72d6709f960c6b82dc3e207faf3 (by decide +kernel)
private lemma c179 : S 397509499 398306057 := k 55 9868 0x4d935370be849032090dd46e49b3c2a67d106a4c0a30e6713896ddfd399a3dae1db8262e5872152cd33a4d6bedcffc38996b05752dde9c9fc73f (by decide +kernel)
private lemma c180 : S 398306057 399103387 := k 44 9902 0x14b457107d615bd8e17487df27332497ba615949e1af6c851b79ffa6887db603b8326ddaedb2fdf510d34015f7a1c6f13dd79128aeb137 (by decide +kernel)
private lemma c181 : S 399103387 399901499 := k 51 9896 0x26e1376a3bef9a3ca09ff5885c163a1ae3b4097965b79ca0517fbaf2d45c3e9209f5c0f900c599e380a2f02799cb00386004f7a1fcb89dc8a8 (by decide +kernel)
private lemma c182 : S 399901499 400700689 := k 40 9930 0x1a9548d29590f5699001aa34467dde02e99290468ad65997b153f5e88904c71a92e3a82edc8e4ed6b41d16776fbdaa2c4b4a2300d86 (by decide +kernel)
private lemma c183 : S 400700689 401500559 := k 30 9960 0xc23114edc5163a466c0191d78d8764e5161fde00099dca116215c7c00b9217250e4f048819398b73875a157ddb46071fab (by decide +kernel)
private lemma c184 : S 401500559 402301139 := k 45 9940 0x9460a0ecf286eb678385d6789599825e5305e88996286ad4553842de060df92226815e7f8f2ebfcf94037a927b664ca99257812d17df96 (by decide +kernel)
private lemma c185 : S 402301139 403102631 := k 45 9950 0x7775d439e68129427869f70301a6c6b9cccaa30fb4523216ffe28a96f0a44c4e8fa70d08572c0a396030183485322cdab466313deb2fe6 (by decide +kernel)
private lemma c186 : S 403102631 403904821 := k 35 9978 0x47ca7065cd50914f92de55fc971e8607b25311dc82bdd03b8b8198ec8ccf794dff741dade6af07cc2c272e82d3dd0de9ce81115 (by decide +kernel)
private lemma c187 : S 403904821 404707687 := k 55 9948 0x56005828dfe548685cf6fbe3fb04cf2f18834a3209560297240b9bda80f2247782da0ebc105d46e27b409e9095773b4fe2e927b04b2fc889eddd (by decide +kernel)
private lemma c188 : S 404707687 405511373 := k 47 9976 0x1431701df7e4dfd55aa61fc0a1a5a09791e9a0f76cc9e6c269778ef5f74ad4367eeb346b75d7f4590bc8706f16dadbe39dab6999acd3abe1 (by decide +kernel)
private lemma c189 : S 405511373 406316227 := k 26 10026 0xa787c979947870a0e568a69bd4154a2c9b68cb495d296880d45c7ad1b4a87e90c9023d15697a946811db19b2cab6d9 (by decide +kernel)
private lemma c190 : S 406316227 407121479 := k 48 9994 0x65893bb684dd6b7ec05c75aac101d65a2bf0c7de2094631be452439775ed5cf5d980e6866c06919cfa042012753f0de5e39eda20e4f6f110 (by decide +kernel)
private lemma c191 : S 407121479 407927341 := k 48 10002 0x6cdd67bd8ae6603400ca545ad43c8ce07833e143daa9463adfa0021b4320975c73d5f79d7fbc6e66238edee2b880d998acdf7e784eff1d57 (by decide +kernel)
private lemma c192 : S 407927341 408734317 := k 49 10012 0x185bb6e2d9af273b1e52ee127e9fe2c8fc21737529df1616f5095a6f140025bbd892bcc5345c08cf2c602961c7b969dda051f7d14874ee5a0 (by decide +kernel)
private lemma c193 : S 408734317 409542143 := k 40 10038 0x345a75335f3609c15e3ab1e29376c18e60230671e19e064a4375164011161362424ab9793cfb1435ad0d96745b00686260913450388 (by decide +kernel)
private lemma c194 : S 409542143 410350571 := k 52 10026 0xab2f99439464fe7bc5ec5ccf4841efe60a659f5af1609edc455cbd9141de9b645b0f3d100120492685d27a8a20cbb9ac6d7cef1001f179a9fa (by decide +kernel)
private lemma c195 : S 410350571 411159997 := k 44 10052 0x1874150181d14c403ae91f7ff3e7ace7a253be1ad12faf68b7493dd73efa901db370b7489e5d86a012a75ddc3b4ef44639ef99d0d03856 (by decide +kernel)
private lemma c196 : S 411159997 411970159 := k 32 10086 0x54b7577dc7dfb63f77d9d6fdbb6fb6f52b5971fadd9d9b85cdee1f9d81dbc6d3cd8abb8236fb4b687cf6fbe034de32e7e24c (by decide +kernel)
private lemma c197 : S 411970159 412781101 := k 51 10058 0x354450595fee40e4e9afa8d302caa8e1c395420d1041a8088f6ea93d2ee0fa37ec0ce4cf0f76ac77b6c3d2da79e6e99b07e6e99929d8d1207f (by decide +kernel)
private lemma c198 : S 412781101 413592757 := k 41 10086 0x1775f4cb6eeb050f297c3f378947c879840da91553ca1a853ab853ff5aa5607b1ec422ef007d6920b729e66f5d7211f80ffdba85c464 (by decide +kernel)
private lemma c199 : S 413592757 414405623 := k 33 10112 0x933f6cb0b037ad62945845c87b839e0900dc5f23634440c4cf9a92c4a8685aefb3f1d0371f8d73f60354b9d40a71220892e21 (by decide +kernel)
private lemma c200 : S 414405623 415219247 := k 35 10118 0x431aa2d96253ce4a7109f2eab7226741fd55e2d76c4abb3a999b38901f8f11d7b9fec9c142ea8b298f3867a706a7b8c9626e754 (by decide +kernel)
private lemma c201 : S 415219247 416033413 := k 50 10100 0x9a2ea0d2c88dc8fea12b6b78a165b878e657bcd97f1fb3d3c9ffa1e4bd6dc7cb91e4b664f8872347143bb433566989e3d17d481b34a215e72 (by decide +kernel)
private lemma c202 : S 416033413 416848207 := k 53 10104 0x4b38d832ef6fe28d74a9d4d28cd78879f4613216020420049f78f8eefbe2e73b802173d3d312d6d603dec6adab096674f2589cda2796ac45391 (by decide +kernel)
private lemma c203 : S 416848207 417664141 := k 31 10156 0x1193dbb78f2b15bd2dd33a67990fe0b442a65a5d0525c94a91826a7293ed46198d230f4d6bea2d8fba85fbfaa869f4e028f7 (by decide +kernel)
private lemma c204 : S 417664141 418480589 := k 41 10148 0x182c3e9d771a4b004487cd63fd1f9c503e9cc3808a07da27cf4228e0b15125b11029ffcf87bbe3260dd97ebbdfcc86ac7e151b2af2f8 (by decide +kernel)
private lemma c205 : S 418480589 419298163 := k 50 10140 0xa6ff92fcb454eccbb0fd04c2de3702242759b51537bbc3410be7fe021abf60d9efc322769e24c09ec6a8712f972a10ce928f47443f554e69a (by decide +kernel)
private lemma c206 : S 419298163 420116111 := k 44 10162 0x14b0eec538c51de58642dd2f3d885096805def54da91d62ca783bde225b1ec04144ab829eec73f4d20c469f9684f6831c3795a4c255398 (by decide +kernel)
private lemma c207 : S 420116111 420935303 := k 35 10190 0x49dc9027bdde7d12c1422970a11e16c40e8279a4f26a8e1ff1ac6387f62ae7a8053234fcaa0f3c2a7a1dc1c95194734bac7afa6 (by decide +kernel)
private lemma c208 : S 420935303 421755221 := k 43 10184 0x37c1ac23df534bcc4ef89c93cf64c11ba108f2031ac349851ee3965a9d6e9e863f710ca3b31529f8701f051d0f8732608693b83f4cd7d (by decide +kernel)
private lemma c209 : S 421755221 422575913 := k 36 10208 0x23ff8fb337b86394792385afcb8f9f491f003cff55860136c0290a13b0d61a57f54d3084b58f3e33f34ba90be327b85ee671922e (by decide +kernel)
private lemma c210 : S 422575913 423397217 := k 34 10222 0x6cefa7ec045a7f5d131a1bb12de6be55174b3944f349cf627f93182a3940c70bb6e4d700fbf27fc390cb8c43507d4572b76497 (by decide +kernel)
private lemma c211 : S 423397217 424219357 := k 59 10180 0x547e1ffbc1fa3424c3ed1ec740540a7ad86c9a7746c671e6b7c74abead88a08ea6937c4c31877dcbbda21647bf1a9613dec5f4eb30e658da11eebe (by decide +kernel)
private lemma c212 : S 424219357 425042477 := k 38 10234 0xc9ef358180843d24e8824dfb9b235dff589add21f32a8faa1da71264f765dd7f584ec22e8b7ba1d12a228fc1b42496c2e5b241038 (by decide +kernel)
private lemma c213 : S 425042477 425866163 := k 39 10242 0x5791de8c74a2aec6755a04fd34a7caba23378db24742fa15339cb12bca103dbcb15fb134f25d118d68139e96b5073692848cc71d15 (by decide +kernel)
private lemma c214 : S 425866163 426690751 := k 35 10260 0x47e127fe7b4b5a0f59825a19d5697b301ae9d4f97fdd25a696a27cc5866cdd7c9670d10b9c23711f216da626606a2810c57f8aa (by decide +kernel)
private lemma c215 : S 426690751 427515971 := k 42 10256 0x7691f13e24f8fbb15574dc757b162081f7d896688a61c74643b6f209f56475db18f7e70493e3c4f8b7edf230df11c4b2e5fe95f802b7 (by decide +kernel)
private lemma c216 : S 427515971 428342279 := k 30 10290 0x172ebb9aa9b9b2123376eb4bbec4357cf05f0a2f4ab9f645647ef8dac257166c8b685ed8f4b96c886ab80b26587f098a341 (by decide +kernel)
private lemma c217 : S 428342279 429169243 := k 34 10290 0x51c162dd3b7368b8c5f966bb42c4b3c966d63a9993acbbbf238cd057aee667842067563661993460eeb7dc044e0311d5ff44e5 (by decide +kernel)
private lemma c218 : S 429169243 429996703 := k 44 10282 0x190693ba1385b9b908ca0ec94ac747c340c59c41294a171c7aca4259996ad32011f5902497005fc8ce7d71a364a4504ffc2119ee9521dc (by decide +kernel)
private lemma c219 : S 429996703 430825217 := k 48 10282 0x624c5e009ca1837fb89d5afa14659b082457ad1a8b450b8f833a0fb8750c47d4c9bb1befba6f45616d71941663f3ff0f890efe99af657427 (by decide +kernel)
private lemma c220 : S 430825217 431654611 := k 56 10276 0x12e0f3d8e200e7ed1325e24b1d3aff98ee9df7440a0ea72db1d2ca9b1c0bea8aa9cd799f8cbc76abb74be481b00b86928f7b207353b11f1a0bc09 (by decide +kernel)
private lemma c221 : S 431654611 432484529 := k 54 10290 0x14340550c660772dffd30581908e5fa74e4d56ac327f93700a77c716c44b42b3f811c8b7d1e0ee8897ec60444d5890d851345d1e8b787a7cae63 (by decide +kernel)
private lemma c222 : S 432484529 433315433 := k 44 10322 0x189f141bb23f7bb0eedf5b44093224ccc46d5d225b4845c15695a6bbea5140584fa2d12b41781fe90b69d8f415e2ca7d9b1577321728e9 (by decide +kernel)
private lemma c223 : S 433315433 434147387 := k 37 10346 0x12ede4066f94c40df5ce9bfed5cf33a4f5915b42db32036178a12e43c09e80a143ae7069143cdcea567a80e256928f9b490ca452d (by decide +kernel)
private lemma c224 : S 434147387 434979871 := k 40 10350 0x290b5c9dafee08571a6889f8ebf1d94a5a06013fdba91b5544f5f2af0170ab4b2936b7cbd0109b161b7c7a5ac921068ed404687a8c6 (by decide +kernel)
private lemma c225 : S 434979871 435813179 := k 47 10342 0x1349ad4b7db5df6bcd80d9b84784ffaa9cb4e66e7f4790138407fe708d7d107afd16eaf634e78d3fa78c3cb8c13169a0c20976a559a0f14e (by decide +kernel)
private lemma c226 : S 435813179 436647049 := k 100 10248 0xb0a00c482f51e353fcf33c6ded3a50eca76c81bc5458bef82f778fced8484558ce0bb593035b727cc8ad38263d306328ba2cea8f9a7f522e76cdadc2ff6e4559b4f39 (by decide +kernel)
private lemma c227 : S 436647049 437482039 := k 37 10386 0x1abdffa0051fd1a174c2ae4b5ca59da95642ddff0a212048975f74e5d5a1479632ff6da1554ec58b1885a8da5fa1fea14dcd405a7 (by decide +kernel)
private lemma c228 : S 437482039 438317699 := k 36 10398 0x3039a2a59f29fcd24de753a226d78151b885bf652c0b2ccec7f80b31449a93a65ece915b5ae92b5af7db40f00104c099a612c867 (by decide +kernel)
private lemma c229 : S 438317699 439154333 := k 33 10414 0x68399553c9d3f558d89729c69d3f867d29940f951c1345cd57ef74d6c349f2b9f85a986c420b5ca716053be28001b68dd501d (by decide +kernel)
private lemma c230 : S 439154333 439991327 := k 52 10386 0xe56b9770d718045ee8a71f363b5873b16019890ec64494c293bf2a448fb7d27e7b4dd773af83a4ff368de73d331de0229766b40fa944be3ea9 (by decide +kernel)
private lemma c231 : S 439991327 440829527 := k 62 10376 0x778268ff1b47872fc80511e9d29e2256246fff230ce64ae1fe225bf62c9e449cd5d0d41f831705059a1ab1de4c1dae33e8cc48531995bd611846a78 (by decide +kernel)
private lemma c232 : S 440829527 441668321 := k 75 10360 0x4ce5d49e3e0ac34f0cc161866876a01f861606f7f23f9e627412646884f2c5952a5e3a1fe1e2de3a1a5f21135f9ca993ff9de7ce3db706c1735ce836d8a7d (by decide +kernel)
private lemma c233 : S 441668321 442508021 := k 32 10454 0xbdf98f98bd8f79d8977fc5f9be2fd7e77bbb63b0bf63e983aa16ed4af637ee7425eafb2e889e1b92d430ed5f3a8a2faa511b (by decide +kernel)
private lemma c234 : S 442508021 443348519 := k 43 10442 0x417315b99ab3a25fe48eae87b0b1737e1afb4a1ae5bd7f7a5e40e3635dee04f8c801b41a6eceffea7b57a78c99dd18ca5d5ebda35f205 (by decide +kernel)
private lemma c235 : S 443348519 444189899 := k 33 10472 0x749197d66287d6749e175bd43bad3c0289ae4879daf412525f6d79042f8e0c4379fb82dbf82df1e64b09bed98b9c171968a32 (by decide +kernel)
private lemma c236 : S 444189899 445031879 := k 46 10458 0x2dfcf5e7761a55982770ba80b573dd864af3e31907f3d6b6615731fb186fc9e2853a1c87096ef878c29a6ada5ccf5727476c122de1dc7e8 (by decide +kernel)
private lemma c237 : S 445031879 445874833 := k 54 10452 0x14977cc911994caadfa9e6c208d3c4db225eaeb28c01d64849bee286a1d5c150fef1588c910db38aaf297b9e7ecb9c83b0dc1bf696a929186902 (by decide +kernel)
private lemma c238 : S 445874833 446718341 := k 52 10464 0xf1f028b52d78a082b957404db40de5be368d6a593fe9d0df6c5dfc23a0201f3f9cfe335bbb3ae9997439fde8975ae524e86da42f407b1dce87 (by decide +kernel)
private lemma c239 : S 446718341 447562837 := k 50 10480 0xa0119d41bc0c4ff60b58ed58cf70ddb640d648fa76d0045cf28da7a52debc2d35c4b19e0cc06f2a90ea74f3aa3faa2e812d6f3587e10fedbd (by decide +kernel)
private lemma c240 : S 447562837 448407881 := k 47 10494 0x7d8c70a9b29b840790ad442c7e3692d9c4347b3821bc5fcb955bc66e4c7ec5bdc0629ef5118c7ee92a95e19358340e44a66f8ee4ce18d6a (by decide +kernel)
private lemma c241 : S 448407881 449253929 := k 40 10516 0x1ed0b115a164b413d2e52d2791bca21016f2b35038003bdce6035e97a114bbb407611c59733bd7f9e53409577a820195c5ea116447f (by decide +kernel)
private lemma c242 : S 449253929 450100831 := k 36 10538 0x297b2c5678e5fec4f78b417997633bd9768691528048f2b5e941164745e0941bc098157b0a511d3a59389e5c5e53dca4850448a3 (by decide +kernel)
private lemma c243 : S 450100831 450948689 := k 25 10570 0x6562897ebe4a38a423f76d68484b5430bd64e0471456788669fbc4772fa6969483fa6ffa0a0b86578baa996fa5ea1 (by decide +kernel)
private lemma c244 : S 450948689 451797301 := k 56 10516 0x1492b9fa3ccbda771e504b11fc226e4bf428b7d9d30d91b0fb993b9c3fb431549f2d7562a6ea9b25c37b7332930fb19c389835df60c17ed5ee35b (by decide +kernel)
private lemma c245 : S 451797301 452646839 := k 49 10542 0x1478871aa83b2a56afeae792aa8711dd51762610beed0b8c09ad0604f55f9b7f99409e7535f79a75510cbcaea58c8b37590a28d967a77cba1 (by decide +kernel)
private lemma c246 : S 452646839 453496873 := k 41 10566 0x1241f745d03bae9bb152ddf7f0927ac20a30273f5dd4857264ee3865693937ebd53d5c44c31ac4aff625c365d22bb4e595cb87c7c6c1 (by decide +kernel)
private lemma c247 : S 453496873 454347917 := k 37 10584 0x1892ae421cc8d294cf298967cec15baa044564362788227a57a6358161c783d1eb7645be38a3add999fc2960c2b3abd89c82cceea (by decide +kernel)
private lemma c248 : S 454347917 455199709 := k 34 10602 0x6c9e98b3c2a5619807bf8aaec5e03ded0d2258e1c0ecc3cc29388e03ee1aed887b96a7cbc05c7a275cf89cf665a1d995734442 (by decide +kernel)
private lemma c249 : S 455199709 456052169 := k 34 10608 0x37abccb3ec178890c3c1f8eb1cd3b7ca281d46c1707dc967e6691a4164d019fd3e4d21c9eba7dfc9106af79fab18bfc170891d (by decide +kernel)
private lemma c250 : S 456052169 456905569 := k 40 10608 0x33246a4f7df6584ac0ec9a70fd00018422e35e7188916341082b6dd9d45c7dafd50e73a6e5f40e4ce121c47b84cebb0f68daee2eea1 (by decide +kernel)
private lemma c251 : S 456905569 457759559 := k 52 10596 0x1065123420d42f184bcb4575e65c00a11ed6115aca18830144241dae48e38be8d442e2b3cfb43a84b9683726cdaf7d5fd291207cc8463093c81 (by decide +kernel)
private lemma c252 : S 457759559 458614379 := k 64 10582 0xffaf7a8faaf4f77f25b3df3e7fadb1fbdc56f7ceb5dfaf7df315fce39ef676dd77b7ab39d35f3acb9df2ababb2937eb1ef793ac77e2e940e39cbadf1 (by decide +kernel)
private lemma c253 : S 458614379 459470177 := k 32 10654 0xfbf5cb73d7e739f7c78494717adc1193a51b63b6cab9c973bbef3988e77d1ab5caab5b865d8e711be4e38bc250b4f536e353 (by decide +kernel)
private lemma c254 : S 459470177 460326749 := k 33 10662 0x5aefe3adc088f6d983ac2b82a04ef685822d52786792a4d4fc9de12ec77f6df011bf40dbbd72ba6e39ed4bf537fdc07084dae (by decide +kernel)
private lemma c255 : S 460326749 461183969 := k 39 10662 0x71c7b694dcb051721d69ff178f481bd59f9b111f005477005b898f255ce91e60130373ccfadac69d895f9df756186c50e273853946 (by decide +kernel)
private lemma c256 : S 461183969 462041959 := k 42 10664 0x75e92549cf6730e90162e15eea3a35e6e43d0981dec3868ba8683408e86911296fc793805d636040ff95872e5b174a2529a1dd0ed7c7 (by decide +kernel)
private lemma c257 : S 462041959 462900827 := k 36 10686 0x297910e5c69bc2f42af90479c505f9d521474f6713a7fc61d94e9de44f06223510376e5b9f8adeab08c3900c98ab0670a9ab7ec3 (by decide +kernel)
private lemma c258 : S 462900827 463760543 := k 29 10710 0x149c9395dd17a90b6a0075f9164b64be928c82c6ce46f991b79200f0ed626cfce3a5f50a910fc481c5f6e2bfb658e8549a (by decide +kernel)
private lemma c259 : S 463760543 464621233 := k 52 10674 0x10607022921b4ed5f8706716c469d6b2148b52cdd6cf691f9bdd328e8873335023bb9f974152fd07e5ca32422a8e7f8663dd5b09b7086cefb34 (by decide +kernel)
private lemma c260 : S 464621233 465482551 := k 37 10716 0x199015fd1f1b8983880eba964b78fa334706716c5b4667ef918ab75eb6d63d1405d9335aad7cb253b4829defaab7415f034309f3f (by decide +kernel)
private lemma c261 : S 465482551 466344943 := k 27 10744 0xf2927d19fad853a57e0680f98e9f8f5fcaa9aa104825775951ca391a5c39287b733a7839a333ef284c3c860fa233b44 (by decide +kernel)
private lemma c262 : S 466344943 467207731 := k 47 10716 0x14989f57188db097296411ba62a8378d4572f2b99ba883bd17a2c8abc9dc433e563cc0f47108ee9a6b8edec31eb869fd1abc9a0adf17fb0a (by decide +kernel)
private lemma c263 : S 467207731 468071399 := k 42 10734 0x9e5efa38fdacd2eb6e792236776d6cdbf2bc6c2232bd9e3a202430eb79b40a4572d64acd41138539a32a55a546a52d67e74aaab87ec2 (by decide +kernel)
private lemma c264 : S 468071399 468935911 := k 32 10764 0xe4a3ff687fdc9dbfdeb8e2212efb32f57127e81ee5e55dd536ef25798b0dd66a6d6f92025fab5f91c61f9d633456b0cadb78 (by decide +kernel)
private lemma c265 : S 468935911 469801403 := k 60 10718 0x14e7af116354975413bb2573642dce24fb9ab2b7dabf2a9d59af5237d6fd00b9cf29dc1297786286610eb6c39a1336ee21b2c7d84640817859be2d7 (by decide +kernel)
private lemma c266 : S 469801403 470667497 := k 54 10740 0x6f4e197857730eae4773186a80917429cc5876fb202bb630f7714a1af04c95c847bf775332b0ac20c69d4029c48d4e0f7dba133fda542d64643 (by decide +kernel)
private lemma c267 : S 470667497 471534487 := k 38 10784 0xc4201a4db24f1daf510cb932de782afe7a920846a7d8f4290a474c1d48583ca99c33b607ec9deb4283b09d3db4aad1d9fa9df24a5 (by decide +kernel)
private lemma c268 : S 471534487 472402387 := k 34 10802 0x7f2425daf8d0d6545fba1e3e2ff8c19bb6923b943c95fe25b1d767ba3da2108552a39687fb1cfce366185117b68d13940ce804 (by decide +kernel)
private lemma c269 : S 472402387 473270579 := k 42 10794 0x76e961bf24371228a6d7cf8f23db9048eb0b202c0998b697fd3b5b6586a3b0530ee1b30e35bcc69cecb6b70dd4b036df529cbe24f7de (by decide +kernel)
private lemma c270 : S 473270579 474139951 := k 35 10818 0x4ed60342a363041187bdb6721313bd3d335cbe586ebab8d1ae9a9b6a6e205996cf9c45e31c00788e97ca204d2aa365555d9536c (by decide +kernel)
private lemma c271 : S 474139951 475009889 := k 60 10778 0x1631ef6188cff265005097ffd65a98fa60a37aad3aca7305fb6b7f7db029ae335486275af3edffde1d2c4c253b5ff5450e09d78b05c8c058b7f285b (by decide +kernel)
private lemma c272 : S 475009889 475880731 := k 52 10804 0xfb703efd0d21b5af7407227b56220ef19d72a018b82bdde277714c5de62b6f38231b4e4173fef34525fee8ce7c6ad595dde239b280cfe29ee8 (by decide +kernel)
private lemma c273 : S 475880731 476752357 := k 42 10834 0x35df87a70cb1fca0dbdf127553239df9c0c8b8f7175bea9f3bc4d5804d08f4b3dbf9fba5fdbd50d72ddb6fee1960bd141284c9699757 (by decide +kernel)
private lemma c274 : S 476752357 477624769 := k 44 10842 0x1acbf62245a63f52b5dc882f14cd6cd811307a05ce99ac8110dce89d56192e6eaf97721f2dcebcf994723437b2b00a6ffb00885fdaa09b (by decide +kernel)
private lemma c275 : S 477624769 478498061 := k 46 10848 0x22ae3317aaaf2ac5a699a019ed6ed5c840da6e3c76501ac13201a83ad85eec94e61129bf54e1fd7f00e604ff3e51918960dea67af4086fa (by decide +kernel)
private lemma c276 : S 478498061 479372107 := k 35 10878 0x4288a67fc737b036340806313e9b391f230748387afa0e6d8ec1395a4e5d3145bbda8e6bde8b6500b9552fa53dc39a922fa496b (by decide +kernel)
private lemma c277 : S 479372107 480246827 := k 57 10840 0x5f9d5649817723651bb5058f822f23ccb7dcbf93d99a4cb82f007eabb76231b0d9af91408bbba7a7b5ce3cb9500dc1d4b0be421f679bd7ac491c0 (by decide +kernel)
private lemma c278 : S 480246827 481122569 := k 43 10880 0x1fe38c608e63d66f4d089a240bac78e46dd2dc1d223c5e742a740114bc681d29170018c9d15461a99ba10aaf34a4c7985b396902156a9 (by decide +kernel)
private lemma c279 : S 481122569 481998983 := k 55 10868 0x5957bc58d7aedfa2f5df9d2052d41271dbe14dea070ec8d1991afefac7767c383a9b1fbea0903ac6f377e0f25b0b3b977a6899b54c6fe8057735 (by decide +kernel)
private lemma c280 : S 481998983 482876357 := k 32 10924 0xfe4dc8c2d5d7910ccf92be7d7e62ca8f155a4a9eeee79e2b5c0f259eef9ce374fe5c3bb236baf39ccaf206d317ddb3adced7 (by decide +kernel)
private lemma c281 : S 482876357 483754259 := k 36 10922 0x2ec4241bcd9c4b5d5bff218a9620040858c5edd6af8d1e94b3e09fdf77e6fff2d7fb79d6101d387f525290c9150ce1861ed2787d (by decide +kernel)
private lemma c282 : S 483754259 484633153 := k 71 10866 0xfbc5521acaedb0e1691d94531bfd1b3ee93cb28ad453810b228a2126f78f2a9c208267f63910ae9fcbb568340ebe17a20cb5c36d45e3b35d0751f9b3767 (by decide +kernel)
private lemma c283 : S 484633153 485512903 := k 39 10940 0x50d3715138257354bd7c3df0fa225edc834dd6f7e1be60c379e18474b899848a891e5bce9244bd7fc332e4634fbe5d45c6ce0f4aad (by decide +kernel)
private lemma c284 : S 485512903 486393181 := k 52 10924 0xceb56997a6aed54cd8cb5ab337f0c7afb47e55ca1297a8fc026d3e8cd274bfaecbf47fdb787077cc288405304391142fa542fb60385dd4a8fa (by decide +kernel)
private lemma c285 : S 486393181 487274681 := k 31 10976 0x1292108737e0e14c99e6985db153ce0f529ad922594e35473b40c20b1553591e49773e55998e9d0b552b3d3945474c16d6c0 (by decide +kernel)
private lemma c286 : S 487274681 488156629 := k 40 10968 0x1efed734c45ef03b92e190538569832ec97d5a413adce57da2a8b9cae95c340bf9ee36353f8a137bd691fe9429371534f068b941843 (by decide +kernel)
private lemma c287 : S 488156629 489039227 := k 53 10952 0x35bd0e4e1d494e6a35d854ac36c9f08e9ce691e5c89df99768832ed1d7a09f085d49005988723e080b44f5f2095fcdad84bd44cc83a6857c95f (by decide +kernel)
private lemma c288 : S 489039227 489922777 := k 38 10992 0xa776a9a5eb9e7413ca9238a69f5a543002c75cf02cf53527281b18b5d4f83d5d24fbd0d1b40ad2876b90a8cbf7aeac12340dc4563 (by decide +kernel)
private lemma c289 : S 489922777 490807139 := k 40 10996 0x2b1bb77691af1ae0604f0b6e21f773ed808d3455d2fa5ba8ae2b73d95030132f7c687e6831a49407d7e08befc7b9caed872d1e05c21 (by decide +kernel)
private lemma c290 : S 490807139 491692529 := k 34 11020 0x748f3cd161d8988735376e3129a23d3280d92f7941c05801847cf1ac02b29f0c3ffcf23a39f01f43e3e7123c7c8dbc75b0c317 (by decide +kernel)
private lemma c291 : S 491692529 492578563 := k 44 11010 0xd70db14201bb03175b9b2cb0c9eac8ea3c848509ab50e716d56f1ce5fcdeb4d29cef881974afaadded75ba7071872ae3f3930f267a19a (by decide +kernel)
private lemma c292 : S 492578563 493465403 := k 46 11016 0x3c4322643e2e81db423f41a19d2ebb4aa157637f41438f2c9f7bcdf8a1fabad6346baf3d26771865b84ccba038479feadc58e7b81aafb5 (by decide +kernel)
private lemma c293 : S 493465403 494353231 := k 41 11036 0x1409bea97189d0dba0f2d63605afb3900754ebfad22ac07f2a876bb4747b14a67fa69af30d7ba75bfdf7c655783525b34ab0644f08a2 (by decide +kernel)
private lemma c294 : S 494353231 495241763 := k 47 11034 0x14287e970781589ab54cc57e13836b74ca2fb4be5af8902b94d345b57e41ab5bf9b218a29d00a3e1b1c14fcef0085efbe0edd143b0b2b018 (by decide +kernel)
private lemma c295 : S 495241763 496131109 := k 44 11050 0x19b5299976f9755a37aa0a4e23f504e4d8639614f5995b340b4daa2e7f484048d50c80c854562c13245b3ba7fae7b3b98e69f1dd7f48b7 (by decide +kernel)
private lemma c296 : S 496131109 497021039 := k 53 11040 0x3fe29a6a32bd1c10a64c126eac53c2c39cb4e1794a3b1798a5abeef1eb2716f0e40d201af9e040824232bbef2880412838f84bdb33cfd6e1b01 (by decide +kernel)
private lemma c297 : S 497021039 497912017 := k 38 11082 0xddb17cad68f2b7ec7586195a0c3f4d4e08e17e40e0db180f66a8823b6f52b1efdb8adce9aa81e99785e2bfd446cce4aa0b9bac101 (by decide +kernel)
private lemma c298 : S 497912017 498803869 := k 55 11058 0x473013542ef5d28d763e796a3170fdd0d0b11886a9e1008631199017fe2adf8b26f040864ac10948baa5645a433d0bd393bff1a5590b03baea9a (by decide +kernel)
private lemma c299 : S 498803869 499695949 := k 60 11058 0x1427ce69a176748f2df0ec13a7a3bf1a696e608c28a041b8e6e32586324e247f359a8d41a82aac29c31304aeb6e564388ca217cf0eb420093056552 (by decide +kernel)
private lemma c300 : S 499695949 500589113 := k 45 11098 0x7a4ac034f93a2a30e8864a64f52ea0d62e0a2eecd4bbe5649296398c39b5a540684da9a43449f71aedbbb57f2456f9aaaa11158938fdce (by decide +kernel)
private lemma c301 : S 500589113 501482987 := k 40 11118 0x10b761714c75152eaf2cedaf6deb4b8dda198f3f5a0657e963276193f9917af1b379a6c9bf044dc06c051aee9a921ec79c97bd0ae5 (by decide +kernel)
private lemma c302 : S 501482987 502377721 := k 49 11110 0x1e0df65c095f8a294f6000c2e1f8ec89c0be516d55388ba03bd7986cdc44e0dd1b3476093ed9677fbdc11feaf83f8333b41be7ce83ed1da67 (by decide +kernel)
private lemma c303 : S 502377721 503273317 := k 53 11112 0x3cdd71e43a45859dde9ff11bda63f51c4f4df57aba9c153f8ef2c9f243d049e41288f578140949a1f32c1a5b8897fedd3564873056f9a999a02 (by decide +kernel)
private lemma c304 : S 503273317 504169873 := k 43 11142 0x37c3ec9123d6632fc2bb393547a04ce313dff4ceae89efb2c4dbcd8cff1e8f71a22ce55906bf37223a3041586e3c26171d3e7a92bfd88 (by decide +kernel)
private lemma c305 : S 504169873 505066943 := k 35 11166 0x4ec39994c0dd1ccbf170c20f6efd0e65d791b81262990d50d1639ee36b9e25d4e77b7848fd78fb64ba5174e52530fc4846207a9 (by decide +kernel)
private lemma c306 : S 505066943 505964873 := k 57 11134 0x3cbe9c5dff88d8bdd9f7245f30a64b0e25eadccb21838d5b6f4ed2b4b74804f5ef2623b4655497a0310d01600a98af2b77cc911c1531b7d9d8b55 (by decide +kernel)
private lemma c307 : S 505964873 506863681 := k 49 11160 0x2282835e861ca8b311fa9059c2b184413512193ebc6b3af0b9aeffbf485ad6e553f89181dcfed8bb5485e01b44ef406771380f993052792fc (by decide +kernel)
private lemma c308 : S 506863681 507763063 := k 48 11170 0x5e8662dd282a7d162991fe6ad9712b5922476c77a878128730279790664083759adee96b6a3a59cff286df69c247e9050f4cafa59fe0b802 (by decide +kernel)
private lemma c309 : S 507763063 508663523 := k 40 11198 0x3310abad819d01d8b19900ffda892f7f0a9a778940987be7f45f8de7c73cb32342c9742f91190071a77fb027198f228c80405223eb8 (by decide +kernel)
private lemma c310 : S 508663523 509564723 := k 61 11166 0x40c7875c4338200bc45d6453f5722bab25253df8a5aeb59190a62fcb8d4963d79bcf3ff8cf7a1f2abe77ef8b96d9803c6d174d33f629a23a56be774 (by decide +kernel)
private lemma c311 : S 509564723 510466927 := k 49 11200 0x22b5c3537ec88e5b34914a07f8b1e537ff61ec4bd8756ae5fac173fd8727631871bc5b8d15a42b962363e1630c6d43217d858045ec5257bae (by decide +kernel)
private lemma c312 : S 510466927 511369871 := k 38 11232 0x7d9b16e8dde909f2aa8b4f3bf5226fa8244e4bccc3a50963ad8e8fe7b38f84f083edbe21b36441925a2073702fc3686afd2e85ae0 (by decide +kernel)
private lemma c313 : S 511369871 512273453 := k 45 11228 0x96a2456637ff72a39110f659753507818d9b64ef9431ef48ba579abc351324c8625d3ec556bbb35703e73d31e3aae05eb83d717fc9bb83 (by decide +kernel)
private lemma c314 : S 512273453 513177761 := k 43 11242 0x2982183554b344aa1de61c600178426282bed60769b2d4854810620c14a4d6d742c5862c2c95d3333c173bab522689ae33a005310009a (by decide +kernel)
private lemma c315 : S 513177761 514083127 := k 38 11262 0xde259ab51416b1ad76bc0fa93d8c45181f61d97629590ab07c2749ba539e251cb33dd0e1329e5a4c94359ffb4d903a02ac8975243 (by decide +kernel)
private lemma c316 : S 514083127 514989283 := k 43 11262 0x3e4c8195d8136441fb52a226c2dbdeaf048786952d82c30e42202095338e5d1240535b2baad28633612d1df5a8a55bfe1041bd8af2366 (by decide +kernel)
private lemma c317 : S 514989283 515896289 := k 34 11290 0x76ab29a35c5b4d58b2eb6f6c84255b6db194117d76f623dd48e032ea69549ff9933fa85e45c6e70f048ee5313e06a9a50ea201 (by decide +kernel)
private lemma c318 : S 515896289 516804059 := k 39 11288 0x692dc68297989d0c0eb777a136b0c91cc9e56850c961cac3752ac0e52cb085ba9c60eca34db4efb348c3ad83419a2bcf1e23235841 (by decide +kernel)
private lemma c319 : S 516804059 517712603 := k 37 11304 0x15cb5c498d21f56f42327c8ba26d2398a99733f45d2e4ca3cfbdee3f3eb1e95b383ed2223fdd41c90d6bcda50e33860069227f9a0 (by decide +kernel)
private lemma c320 : S 517712603 518621947 := k 41 11306 0x15f21f138cd6e8827c1b658a0f94db29f3dd062c99fc91df92aed3d449f1e36be537fede9c2b72c48b9724aee73ff62a9c82bd5f24c8 (by decide +kernel)
private lemma c321 : S 518621947 519532043 := k 42 11314 0xa2d1d78b0a5cbecf442692939e58aa3e8ababc398d4387ccbaba54910d2531eb096e05122daf11281c8c8dea21d66d4b0b0a95795c00 (by decide +kernel)
private lemma c322 : S 519532043 520442809 := k 44 11320 0x1ab3142df3f631921affd4d0d579d612edc9ccccb59b1f2d615b909377179e6b64655e01d17a5c40b601036136c73a2e227834baedb621 (by decide +kernel)
private lemma c323 : S 520442809 521354413 := k 57 11304 0x6161da343eaa55923ed13957923eebf63b6b0a2a101163b62c60bfc408b93ea62e8455d7813353e2fab5cdfa1c8ba02538de79e64dcd8d9e60f52 (by decide +kernel)
private lemma c324 : S 521354413 522266791 := k 44 11340 0x1a6122d7f62011731c1c5d25e3e7731f473ee51158b3f2f97f119dfd10e0195edca1b6434075263fd42cc8fb302aa8214b421a06f0b452 (by decide +kernel)
private lemma c325 : S 522266791 523179841 := k 43 11350 0x34aeee4b1f0bc7aeb4a3c6aed2aa56cae1491f375285fcf99b0ed97eb7a53d19ad69eda37b259947f09fbbd3b95709c449101250aa711 (by decide +kernel)
private lemma c326 : S 523179841 524093923 := k 37 11372 0x138a47ce8f49c44a57531e5847b87cf46ef9e94b93029a555a05dfa503a593b572dd528cc4fb6231a66b18debdd7a688fce543ae1 (by decide +kernel)
private lemma c327 : S 524093923 525008587 := k 50 11358 0x85935b842ead0a33b38ca89d4cd01f1680d11288316f7a21f1f722d8c36843304dce3f269de6ffd462b11ad4db34c1014b7854d92ff16c738 (by decide +kernel)
private lemma c328 : S 525008587 525923999 := k 44 11380 0x14c5eecbc37ea3a8c750f00445e74ac9866829eda2ffdf3b9071572a54192fd8202a4e9b4867409f017313bd2e3dd60cb59fa9cac75778 (by decide +kernel)
private lemma c329 : S 525923999 526840357 := k 37 11402 0x919bb9898524da79164f97388ad52f10ddcdc32dcb26bcbcd26e87a98f5435d38394312265f5a70a63514260b652bed979df5747 (by decide +kernel)
private lemma c330 : S 526840357 527757487 := k 59 11370 0x61aa5b59f254912ad6c80a417bafb7e6cbfff95cb99aa1af8322214e4bdbdb236e64946231cb067110ed41b57756ec3f2b0c747a718e24ded5a355 (by decide +kernel)
private lemma c331 : S 527757487 528675451 := k 52 11392 0x10108f7104f213b302fb12282f2ec1dd4fe7ab47e65eca5f6a363c5afdeb07f3cab690cbeaf0badf483bbaa6808180749cf7979f6ca8796d00a (by decide +kernel)
private lemma c332 : S 528675451 529594229 := k 38 11430 0xcb60e4cb10e1daac6f48da6bf04588a80ad832b3ed54b5824c5cfc1cbc78da349da0539f092b52afa8e9fb96e7235f3c74c94fe92 (by decide +kernel)
private lemma c333 : S 529594229 530513639 := k 46 11426 0x3800f6afa23cec86dc1c41e54e2746b287e29710ad73509dcb27942b91e212c943b002b27f614090faa88273af7091ae1141d197d254148 (by decide +kernel)
private lemma c334 : S 530513639 531434039 := k 31 11466 0x13df65e8668c04cc0f160744be814841cba7d6523692c3c878853b81657ff74370f5803149e4a8b64f6563c670c5a8239dfc (by decide +kernel)
private lemma c335 : S 531434039 532355069 := k 46 11446 0x34aa0f536f2e6690e9ac1fdc7d8e9802bc8c8073e5b53fe904dacaa0ba0f47d945a3b92f374145b4baaa037ec76b48577907a4708d171ee (by decide +kernel)
private lemma c336 : S 532355069 533276659 := k 49 11448 0x21d5d6a5115d96be252691807526b5c7a23fef0841494c2c79491218d178de3eed0759b9e6209f20d3985d66442497101f98ea66c62d8ac8b (by decide +kernel)
private lemma c337 : S 533276659 534199469 := k 33 11490 0xaa29a3c73ee29443bf9d57368445efe53e8de08d39b64645776d64b4fb937226567a12fe5dd21b814f6712006679f106f5aed (by decide +kernel)
private lemma c338 : S 534199469 535123013 := k 51 11464 0x2fb7ebf57d9e4bb438482e0dd265e94026af5e6fbe2894bbdb45493750ca0d56c056ca046d0f631f33256b291366a020f65065e75b1b2aa1e4 (by decide +kernel)
private lemma c339 : S 535123013 536047241 := k 55 11466 0x510136463ca8cd4e825a34e2b374f79574cbcfdc510d2de8d46080486bb25f570fd8a7d9b79c1b443db7a203dac1686a812b3fa8fd292f35c248 (by decide +kernel)
private lemma c340 : S 536047241 536972593 := k 43 11500 0x390f758f5df32df2cbdc0526b6adac1f45af12434b4c1de7f75bb658be99e6a50fc2524d3526698687c40fb015df0c8ccf0a2a4d29c14 (by decide +kernel)
private lemma c341 : S 536972593 537898477 := k 36 11526 0x28df9de42f23c2716ca31589c2f153ffad19a1a916ab374d7b6488a73b9802fe6008eecbc3a603aebdf08075a21235ae41c17a3a (by decide +kernel)
private lemma c342 : S 537898477 538825181 := k 38 11532 0x8ff810c2582a5bafb9b537ba40d91fdc5fee80c240c0e155b97babe06f615bcaf6163a885ffdff8228f4559a510ff7fafa5c9c600 (by decide +kernel)
private lemma c343 : S 538825181 539752819 := k 53 11512 0x35e443811ea5c1f39308d0e40bac87b9a5b344b4e87cc4b5ab4e7c7a3ad9c38cfff9447eb4f094be4a44beff0d3a50488864dcf233c428eb06b (by decide +kernel)
private lemma c344 : S 539752819 540681187 := k 40 11544 0x22e0664408daf8d0d316de91e4ef37fe324beb5ba37f39765e0716b26e25d30a34dbedf1d877c969f7ce4c3b309dbd56b9da0fc8be1 (by decide +kernel)
private lemma c345 : S 540681187 541610557 := k 31 11576 0x13e1f706a65a07ab1a7b9f62ed6dd129fac5c7e77bfa31153958916fb416681754387b74623d274d0e74feb272946b8aaa1d (by decide +kernel)
private lemma c346 : S 541610557 542540549 := k 33 11578 0x7c87a7f8a73bf02bed694c72c9a0c04226a27f0a51f6b7e4b38105d1208ff889d7efaa27668ae7d8eeae1aded8272fe855e94 (by decide +kernel)
private lemma c347 : S 542540549 543471449 := k 49 11558 0x229668a06bdb7cde79be4a795bc59c3f52b460c00368fec6cab0eb1602a3fd022613e04f33963ea9119b5e076f52df7b4dbf68670fdd6663a (by decide +kernel)
private lemma c348 : S 543471449 544403129 := k 60 11546 0x170a96915903a6b867669c9232497fb11575d0b59e8a86ba509922cbe941a13fe415566cc5983255156ca78e9815debd12b2ff37b12f82a10d1c044 (by decide +kernel)
private lemma c349 : S 544403129 545335561 := k 50 11578 0x8a73e5a530b351f02fc184d0da3e45d51b8df7c235a1fbbebbad956c3392f2ea4557730acd20cfdcb8b2025965f434e870c65ad74a71d4d15 (by decide +kernel)
private lemma c350 : S 545335561 546268643 := k 58 11570 0xf550e56f8b0547fce91d4fd79cc48c2bf8b7b821e142eca4de513bec23a9e233bbfe601bf2d5ffc8a9c7773e7eb6901a916b018be7a4a1fb489fe (by decide +kernel)
private lemma c351 : S 546268643 547202473 := k 39 11618 0x6bc888f2ceb00152fb3aa0bd6c14cf4b7bea650841bbb6620730d917c3b3d3a3b9fed034c4fcd9fe306c759795961a20f3001da72b (by decide +kernel)
private lemma c352 : S 547202473 548137237 := k 44 11620 0x1ad349bb8a59f9bf49855fbeeca425fb9be1db67504855103906885609cb50998891f8d9c2af65cbbbd411f3d29f761565b167f14dc94b (by decide +kernel)
private lemma c353 : S 548137237 549072793 := k 43 11632 0x395ca2a9733a2a7db8601f5304f75a597cc4b88512eab70cf698246ec94e07a8691aa6c688b290730f7aa49aaa9bb6a44b313a21f6752 (by decide +kernel)
private lemma c354 : S 549072793 550009267 := k 49 11628 0x19a3629c31b35f66256022a9c4579ada1d221a20a8cd20b5dfd70dec6be22fd594da3df9d93947646f5a86d65b3dc3005e449e386733c720d (by decide +kernel)
private lemma c355 : S 550009267 550946471 := k 33 11672 0x93a6797a3e5f0e987814a6bb3c948c2bbd69d5efa291ce7699ec16605d8f429d9ab3ca2239a21d610ea8630b29d5c7470671a (by decide +kernel)
private lemma c356 : S 550946471 551884337 := k 44 11656 0x1a4b849fd447ed375493613b9bc325f7ebae4f50d4be2f2999fb2ea0d98ab155e3252787eda367db21323b48f3a5f3313e2fc914b3051a (by decide +kernel)
private lemma c357 : S 551884337 552823081 := k 37 11682 0xe8c11a795be416c2fa0eccf75b4dd0a65a5f1130aa773d6141c885ca2d59be3cf9f787b94169cce05fb3c5e51c6f7715e84cc62c (by decide +kernel)
private lemma c358 : S 552823081 553762463 := k 52 11664 0xe7bf370ddb3b72fb69a7583e189da482d7fb903d10d0564024590b691c175ca8cf554bd3ecaa68907160d4a2a541c4d6e4b637c9e082a7a81d (by decide +kernel)
private lemma c359 : S 553762463 554702783 := k 35 11708 0x289b658d0a32be8dda07fce6a9f2a638c08b435fbb9026f20927e83b3af61ba2b74ee58a5e59185e24b60ce0ea3f5fec4d094ea (by decide +kernel)
private lemma c360 : S 554702783 555643757 := k 52 11682 0xe2ff2a3c7263e08eabcdf1d446ff60739dabe5768e22a201cf54311e4c68fe5ce83f08d63397b964782bcc83ee0afa696c5b5e0921b97447f2 (by decide +kernel)
private lemma c361 : S 555643757 556585721 := k 70 11658 0x490a5acaab2b9679e30903992773b47f71d86901110a6eb8ec0d01a987f94529b662df67feffbb9284f8bdc2a8ca86b6173578d957052801e47c8ad8d28 (by decide +kernel)
private lemma c362 : S 556585721 557528681 := k 31 11746 0x12c544b35b41cc4ab1e20ec92bf2b93bb899a8f72020e6bdcf289982298de94a6c395a349f3e38364cd17265895796597bc2 (by decide +kernel)
private lemma c363 : S 557528681 558472217 := k 32 11754 0xa4bfe5fa6ff61feba6cecf9f1dfb19a4a77672f3ab29bce89a026c2cdf2ede37cad594c56586e831c6f79d89fb906f8931f6 (by decide +kernel)
private lemma c364 : S 558472217 559416589 := k 48 11730 0x65a44c5425480afcdf9c2f1cde0aededd52a4088c17148fd7609777ea21d6e617a503520317608dbb61ed6ca9915d955615d1604cac7a781 (by decide +kernel)
private lemma c365 : S 559416589 560361761 := k 38 11760 0xd61cd567298862a4d8f9e5f6640dac19292942c28c07582be71a2fee833f864b0aacf758828d8ba3af4a8049d8f7203394a168c76 (by decide +kernel)
private lemma c366 : S 560361761 561307573 := k 56 11736 0x125b7346dc68812d53c602c63a8337bac64e40572be7586b3d07e6cb13711efd03e23b7df04f03cc3b82d6a20a6db1043c233a94bac1b07cc5e42 (by decide +kernel)
private lemma c367 : S 561307573 562254169 := k 39 11780 0x71137bee563507c49e2f3ac6cb043b3a66d7369f4c355fb75a080e1b3359b4927639a65ce8f02beab0816363501f89e4cbbe4cc578 (by decide +kernel)
private lemma c368 : S 562254169 563201677 := k 48 11770 0x4c634bbdd925da86c79f9223dcec0e9808b939449587e1e58110c9f65f8d12844d9553de64e7ce772072f27997e51c66e830c75c86274174 (by decide +kernel)
private lemma c369 : S 563201677 564150131 := k 49 11778 0x14a6d3d44103422948d4ae4aba0ea9db907d7e73929e71d63f38a0eb0d5d992f58c087070f03ea04eb6c026fa8903f49c38cb2310874eb7b3 (by decide +kernel)
private lemma c370 : S 564150131 565099361 := k 43 11802 0x3b0888bd5830b6f73c07319f50d0372b7bda3e1ea336666ea79faf40b1437fd14430979da76706b6f0269b8ec3e30142bb03f738158e7 (by decide +kernel)
private lemma c371 : S 565099361 566049329 := k 61 11776 0x50807d4d64e1f548eec3dfb66ccf821595046814b87a8fae94424fee5e383ff917447453da5186ec66926996199c9f7f3a53d56a0534d0d8816b2e8 (by decide +kernel)
private lemma c372 : S 566049329 567000103 := k 39 11830 0x711e647f560c07c4741ca5fcf1bae799c6e681c60451210d4fd4ebf15d024e920ba7c3a5ba7531bc14e91c1b438c72cac6e64f7c59 (by decide +kernel)
private lemma c373 : S 567000103 567951437 := k 45 11828 0xa2aff653917b23f2d2f7aa8642518ac58f2097c293899bc2866b62600965d045e15fb8c2fdc01c16d4a930671de962191952463965b517 (by decide +kernel)
private lemma c374 : S 567951437 568903801 := k 41 11844 0x141f8578b71644ccc1a037480fee0303e2caa4b870ba0e99222903471f65cbd41ba084d260612d0ff2dda0d354db037f23f1860e05b6 (by decide +kernel)
private lemma c375 : S 568903801 569856913 := k 55 11826 0x51073c9a18a17d1c970a962a5235aebf8dc71e42aac47d64e98135761f7d9464c1e7aadf4bdf9a4e413c594b83e3761e574ec7f90dd0b8c9da02 (by decide +kernel)
private lemma c376 : S 569856913 570810959 := k 41 11866 0xda425f2061f82a0c97029f4dde5653583cb547b7b8b84662953591f8cff72361b224fe0063720fef37a8fb2d5db1de8eb870e2b6a47 (by decide +kernel)
private lemma c377 : S 570810959 571765973 := k 32 11894 0x9e398fefb3ed3dcaf3ddd4798e278cbf674a5f52bf7a7deb928bb4ada27a8eb7cbe9d7a035a9eaf83e2dad47138ddd82ba91 (by decide +kernel)
private lemma c378 : S 571765973 572721379 := k 42 11882 0x8324f0a3170f6f9cd92a4cb60498a520f0c6d0a77bb4fa1294ce2537b358bb68484d7c9ce5c55ff96ea7c8927c1e1af25fb8b8e87cee (by decide +kernel)
private lemma c379 : S 572721379 573677729 := k 44 11890 0x1ae7cdbef89e794ff33e046806ac4be4befa943471f6a393feaa245439aa3a15a3131128957551d62faa904ac21f4e58deecfb40ed4b38 (by decide +kernel)
private lemma c380 : S 573677729 574634761 := k 37 11912 0x1a09c869e0b2db342e87b4d0ec73e2ed2feeb49a5537d84b5c8824296546dcb3f677b1b02e01986b9a1cad540e4a8342df10368c4 (by decide +kernel)
private lemma c381 : S 574634761 575592649 := k 40 11916 0x2db4a18c4e671c90d5077f4e001a9087887380d4fba8f54a9235c06b599942d55b5d1e0e89b7cb69f99d0e36c7b94a86345aa37e2c3 (by decide +kernel)
private lemma c382 : S 575592649 576551399 := k 42 11918 0x17c206073cb2126f4fac8f1b2bca36f1ebe2c8305c3ae59857ff5e991c05b116fd0a4e6cd539bf3302c23826f9e88bca90d4083ca6a4 (by decide +kernel)
private lemma c383 : S 576551399 577510889 := k 57 11902 0x5ef995bdc962c240419914f531dd29767a5d27fcbb6aded85f623e7c9d44a65d3a8ce43dfa0d6d73eb9de710e4621e6e6a033e7927b2d65b35d89 (by decide +kernel)
private lemma c384 : S 577510889 578471119 := k 37 11954 0x13b40d83d93f3a530c0c1276e61ae1d671682fd69f8d7e13856599f7a90548259d1880e941ddf5fe36da386448f589c0f79cc49fb (by decide +kernel)
private lemma c385 : S 578471119 579432241 := k 70 11896 0x43ec4d93b9aa83c4b7b299318b6d1af32f2f22ecc910e59654d7d0981db373a66acec3faf5abb6598ad473eee232d6019149779c0a36d8d7a0b12e42f38 (by decide +kernel)
private lemma c386 : S 579432241 580394027 := k 45 11958 0xa29e9bd0f89143644205b1f11879d03dbc89980f8b649868cb76f8ecc0b95c6df12b60c5ee38243ad6d50d186134675dffc390cf0e045d (by decide +kernel)
private lemma c387 : S 580394027 581356333 := k 61 11934 0x57a1d41a30e5a862dcc2f2a4f5ef32983287a963fbf3f3666adef2e8ada82049f319fa1f067308c370ec3eb8c61c4276b95cfc5578552fca4778d81 (by decide +kernel)
private lemma c388 : S 581356333 582319861 := k 43 11982 0x41743b11fda02b82f9fb6f6bc42fd7635a48795915c4564b08011b863e1de548efaba2684145224986b59ef3a70df1d86161097c9bc34 (by decide +kernel)
private lemma c389 : S 582319861 583284227 := k 58 11962 0x14f7d20d6fd34ae5501f657c57449b35bd68e82f7a2f26876f52805f52fcc1e5839e5437ee7bf192cf7948bded4806c42e3c493651411bd6e3fc19 (by decide +kernel)
private lemma c390 : S 583284227 584249599 := k 41 12004 0x1713c26c7ea1a16d1bcd7320b6a26383d2cba0d821514a70ef4f8bbdf594f6922854c75a650bc9ec042a7c929202429be81fe880b5ce (by decide +kernel)
private lemma c391 : S 584249599 585215671 := k 50 11994 0xb5e73b57ca65f0cc5ff697b72bf7cc6b95ad18ab110dffb2389e4cbd9a63d31238a5a6d2566522c4a65fe566567a090e8d96163a76e361456 (by decide +kernel)
private lemma c392 : S 585215671 586181917 := k 54 11996 0x128f12238bf93a210af484f90df085cbdb4cd82cdb494bf52ff640b4d33a01fc7cac50c9e988b6e1eff1afee75ae4ee95f3917b24879d1bf4a76 (by decide +kernel)
private lemma c393 : S 586181917 587149657 := k 47 12024 0x146b3e364ecdcef1c47a79b5fee541672a2bf4534221ec56c265a5cd068ba685a3868b56a4a07f6a93153c39bdae8309cf54eda5faf89fda (by decide +kernel)
private lemma c394 : S 587149657 588117953 := k 40 12048 0x35bf84b8f0040134987863bfdb89e0643abbfd036df77df39557c7f70971f703c88b7fa62f4c6829590f89b8876376a9229c7e1dae9 (by decide +kernel)
private lemma c395 : S 588117953 589087097 := k 38 12062 0xe12bc4194cee4f0383cd3bf4d7e473c99f5aef688344c4654ebd2945211b068e5a16cc11ca2e230cca6818ee21d9d03aa6ad3840d (by decide +kernel)
private lemma c396 : S 589087097 590057269 := k 25 12096 0x4d47da467355263bd1abcb4b414c5f0108b3e04ce8aae6a2e96eba9e155b9908a7a41dbd35dd510e076383f383426 (by decide +kernel)
private lemma c397 : S 590057269 591027937 := k 47 12064 0x51e8c754f2dcac077033f6e0eff1eab8b7062503f9aab8ed1109e1077eb5306bea355414c057a5903dcb855d0690e9addac6f4d3551827e (by decide +kernel)
private lemma c398 : S 591027937 591999433 := k 38 12092 0xde28745a304882da154a594b8eeb5b0cca53d5ad34c259dd4553ff6c74a99ec79e59ecc479d0aaeaa5cf8a9090bf44c97123d6d34 (by decide +kernel)
private lemma c399 : S 591999433 592971877 := k 50 12078 0x9fdf45357601c10523ffe37e3033aa295f812e51c913894e2f748e0d7ebdeec17ad52c031b525121172872a69905a10f0402f9a1224410a79 (by decide +kernel)
private lemma c400 : S 592971877 593945029 := k 36 12110 0x303901ef09d0e5a02b56e3e82944aefc9d3e2d75a6bce3d954bd3bf80158ce94d15d990765f3a6a89f389fcb308d834122ad646a (by decide +kernel)
private lemma c401 : S 593945029 594919099 := k 32 12132 0xe5f28f1b6deeffdc62ddc7f1d0669c663d79a71bbe09bae29bcf794b52b3c2e12a4ab6d6f198c371b62fbdcb76c5d90a62b2 (by decide +kernel)
private lemma c402 : S 594919099 595894127 := k 34 12138 0x707a54b453be914d86009e7d35278b63dea0dc6adc493d27b5d95ef92e9adeed9c64982c1c8f275cc2472cdfe3d4be6a3d6165 (by decide +kernel)
private lemma c403 : S 595894127 596869397 := k 45 12126 0x976880888f818a910b00a0d57b5dbf7ca15fbe89ea56e195cd5e1926cf842073bc74243060966b68a99c819a7e93faa71298c7a0a3c797 (by decide +kernel)
private lemma c404 : S 596869397 597845333 := k 43 12140 0x24611c576d4f9cd8058a2d6d228015e84a7d58df68a75500b09d3963e9d6c276c8fb4b58720eb20f9330cf737e1f59c00e9531f3b3584 (by decide +kernel)
private lemma c405 : S 597845333 598822199 := k 53 12132 0x4425206695121c9455f765be3ae08bd89af6f18f6dac29fcf00a8382a5236c57a7d5d59ea4ec6921dab92b8ef789886bc7db3b3875eee90a775 (by decide +kernel)
private lemma c406 : S 598822199 599800109 := k 42 12162 0x82f79e2e4dae0abbadfc18051879ef1e74971afc75f3e9c3168161346c90f75a60a787fb606bdba43edd091026303398c5c9415fe4a6 (by decide +kernel)
private lemma c407 : S 599800109 600778859 := k 47 12162 0xfa30d1271d8cc737a274723a8a133e28c17383e50d0971e72322d861dae75c0fe3c0d47c6713585d9e1c560382761e2de80ac70e64da9ef (by decide +kernel)
private lemma c408 : S 600778859 601758511 := k 48 12170 0x6e784f39ac395b4eb33b728fd615aab7b43779e5c2b0268d1307c8feec45db880b28f520128c32bc3a7e644021f958d32a2bd58305af8fc5 (by decide +kernel)
private lemma c409 : S 601758511 602738833 := k 49 12174 0x23fd071161df42ee43ddcdd487a0d4809e5281033dfebf974d171c6b45767f10d38db3170085cea07e227deb66e2dddc8efb9c7bc1fa8ffb1 (by decide +kernel)
private lemma c410 : S 602738833 603720017 := k 58 12168 0x164edd7c27200963c293d1997c12a23d2625ef3640e2875a9507994f99491d4c512a204eac39e44f5dc89b4410c90afff31fcb1e19d4da5f876730 (by decide +kernel)
private lemma c411 : S 603720017 604701709 := k 37 12220 0x14e73d24fbe5a2820845b1589f1656739fb63d77449677821be9652bca277180ee1819c43a18198f4650f6217b7f3d0f29662618a (by decide +kernel)
private lemma c412 : S 604701709 605684423 := k 34 12240 0x7ebb18ea4816f85ef3ef2cb2254384c7642bab658c539970ac2958b8ddcbee38efa4fccebbcdbf7ff782174de8aa64b3a36748 (by decide +kernel)
private lemma c413 : S 605684423 606667889 := k 59 12198 0x31b5cb4cce615eadd452045cc6e28b65a58430bc819f57d4e4cece0a2e3e3d2eb572ff3fc0fff0ec16fdcbdf28652308e6ca02f053e72ac225df95 (by decide +kernel)
private lemma c414 : S 606667889 607652159 := k 36 12254 0xc091f080c06f0a15de6ec8b0d4a22231af9df852c4f0f10f34acf29b29788d370ebb28174b3efad2a91315095ac516865ee4285 (by decide +kernel)
private lemma c415 : S 607652159 608637401 := k 44 12248 0x19adaafe3d0c958cdc67262de64fb260827b31727a74aac1f5f9313e3d2ef8eaacfdf3b11d4329e3fd6e298739e81623cbbfd86159423e (by decide +kernel)
private lemma c416 : S 608637401 609623233 := k 58 12230 0x1879ebb04fe4c60d4922e083ef2bbd9ff6869c08f6abaf337a0a69b688be8a603f544561f2f0a71213f388d8e630ed2fa81dccefb235a530709ae7 (by decide +kernel)
private lemma c417 : S 609623233 610609729 := k 61 12234 0x47e51d45f85d8e1888d52090e74e1d08ac3631bae0f34c34ded033d09f00e77c4883086e5c43c9f22571c3ae950b17173e5652184e81e2288c6c140 (by decide +kernel)
private lemma c418 : S 610609729 611597183 := k 61 12244 0x57a3d24ad25b3f985e7f294b046f2baa7db37bf54eaa845a04f1734bf48e36e0a6e12d59a5f534cabb70d71aa003211ea93b535a5a0765c458ea383 (by decide +kernel)
private lemma c419 : S 611597183 612585277 := k 50 12276 0xb5c942d50118b45aa801cb10644ee48f4d732836ac72be38361509ac558616203b2c1391e9217b667792e9dcfe491151a3b37e4d7c75b9f4d (by decide +kernel)
private lemma c420 : S 612585277 613574371 := k 39 12308 0x402ee1d5f3adde2926240cddbd49f5167d5104f9573534c6d85579551fde789f717acdd708e47066347b381b655e3610df54fcf4df (by decide +kernel)
private lemma c421 : S 613574371 614564593 := k 53 12288 0x3e6b37ffd28b5fc5c2111a5332336199d7ce2934449acbf903ac3e036e360ca1e47f844da050dcdb26adaa038bf2e73ab38813da8790ef92d23 (by decide +kernel)
private lemma c422 : S 614564593 615555119 := k 54 12298 0x134de11ded76d984ddbc7139dbf274419195fd88fd3210d8f96f56595938fbfe322b5c5cfcaf91d61d1e32e521c81e2622502794f1c81757cda2 (by decide +kernel)
private lemma c423 : S 615555119 616546591 := k 55 12306 0x557d4e3d02308c1a591a9c4caed8c2f47a48ace4be450b774e2a8615edddf8a4816d3d3d74b134b6102e07fed9b74c275a8df49a27fd7c417cf2 (by decide +kernel)
private lemma c424 : S 616546591 617538749 := k 65 12298 0x3742f7c90ca9c032b9b66e8273499792f1fbbe4ad86c179c197cbe888d17b1d3269f4097d3dfc8ca9a937669eb3fca3087f07d0c4c2f2a411cd551c3f (by decide +kernel)
private lemma c425 : S 617538749 618532003 := k 34 12366 0x6cd2f188b886ef5a4bf63c40281c34ba014c519b05dd86fcca2602121122995f64e793e63375c9016c8b34ba95373c9131918a (by decide +kernel)
private lemma c426 : S 618532003 619525873 := k 56 12334 0xf6b3aa6a4478148be965c2e6b321214ecd8aee76a8445291f0053a651c252a88db00573eaf5029e08c45996b37ccb7f2c4b296ffa79181a9d6f8 (by decide +kernel)
private lemma c427 : S 619525873 620520437 := k 45 12366 0x6b557d64c1664343696c5ba5922876b5b8d16331a63338e48828446324968043eb13d9a3980346c382de95df72e71f6271aeab1d5f72ee (by decide +kernel)
private lemma c428 : S 620520437 621516061 := k 39 12388 0x6055a24269de1ab44acf59989835408492dc14a68124694a0cef6d14ea8ca4e3de023e07e18e64b7192a79068a1e605def61d0030c (by decide +kernel)
private lemma c429 : S 621516061 622512311 := k 43 12390 0x39783fcd4e489037c00ba9c0f1ed03cfc0d7056445c8fa305ef52d721efc58cabff76e0fccfd14dd1d0a18d49bd266ccc1c3e1f330523 (by decide +kernel)
private lemma c430 : S 622512311 623509441 := k 37 12410 0x1af9a49e046b946051fb25867ccbe350e8bf93865363c0513dc15237e98e27d36f0a0ead3af42b631923fd3a6b73eeb05854ab7fd (by decide +kernel)
private lemma c431 : S 623509441 624507517 := k 53 12390 0x46e22df42b3eb28ad8dfca338e9232f9ef2521580447d176f053cf87f68d5f8df91639e7a3db4d32e563baf00d5b251cccac017449313d503fa (by decide +kernel)
private lemma c432 : S 624507517 625506083 := k 34 12438 0x666be1c3a401370fad81e2fc31445fd43ed9793822d2aa8ecaf86b0550a19ddeebc912988ba9896bea3b3ce2872375281df90d (by decide +kernel)
private lemma c433 : S 625506083 626505511 := k 57 12402 0x552cac46aab966cdf9ddf17302435c80113ca525345dda9b25a9ad6ae59531c55c3ed66eb3f899400bedc15d5efdd4af4bebc02b51ffd65f0f332 (by decide +kernel)
private lemma c434 : S 626505511 627505961 := k 32 12462 0xed778e77f486b379dff79fbbca6f9eae3a99368da24fbef31de75abb46cfdeb8bde515e6f7ac05f7b571b05f15cc655936b7 (by decide +kernel)
private lemma c435 : S 627505961 628506737 := k 43 12450 0x44a4ea8018c247e85b503cd2607b717bde6efd396a37addb21c5da6524215a858f03b8712edf7f300c076340b3a8c80c422144a0be6b4 (by decide +kernel)
private lemma c436 : S 628506737 629508697 := k 54 12436 0xa798590ba17bc65bd96e4f25000b33ff5c33e5561627967997879ecbf1d9dd554704e1f6528961d8e6295127f6f7bceb9a72ed13cc3c92b940e (by decide +kernel)
private lemma c437 : S 629508697 630511363 := k 53 12450 0x3ce29a02bc81202a4a536b5c404263ad2475dd7fe03a85b321dc8f1cc0c4d06a036771ab8932a29f16aa563a7b0d96dd1a519277000ce71260d (by decide +kernel)
private lemma c438 : S 630511363 631515007 := k 45 12476 0x9bb390bf084cfecea3e76a49ea7fc167c8ee199a401ffa3b163c1611fc2b35607865743d4f60e65e553134ee2206913b6bf72bbdd6cb6e (by decide +kernel)
private lemma c439 : S 631515007 632519429 := k 35 12502 0x3f55d76f42e11261fe264340b85e07ffde49d5b58efd793090618539fc680668d284aa643edd38166f1d1029269f3e18c5ded1b (by decide +kernel)
private lemma c440 : S 632519429 633524449 := k 41 12504 0x1677ecdf02f8991bfed5599b719f96a2e1a8c9bc21b82527d4537ff70696988e164a0f63b241b289dad830502207ebf874a9a8b04306 (by decide +kernel)
private lemma c441 : S 633524449 634530037 := k 40 12514 0x2718031ec98e4ffc307597335f06d5ed4bd751dbf1126443a6ab6bea5a89beb610c6224d7e642f7d332153bfc4259eae2f38a090781 (by decide +kernel)
private lemma c442 : S 634530037 635536771 := k 37 12530 0x19ffafb0a7d7f6bad3930ef854790b21815fc70f9f007df7d0ed4e43c53f7aa72be099d9b99ce4ec40ce0a0d206fedc837c96ee27 (by decide +kernel)
private lemma c443 : S 635536771 636544507 := k 34 12546 0x613318500a77fd9b04a3125bf3370db7ddf1d96749d74c36fd6105c3e549e7308feb22c5dac51edb95031ea24985b914d9e883 (by decide +kernel)
private lemma c444 : S 636544507 637552813 := k 52 12522 0xd7bfd5f209fbcce51896717bb4c1cd5e362f21669b1795f216f10095be6b32238ca73c0bed3ed93d7a779a7bae8d1f88a67a205e56d203bc3a (by decide +kernel)
private lemma c445 : S 637552813 638561953 := k 50 12534 0x91a5b8cdd23b4d7b068fb8a73136d0635529a0ff99e5666ee5314a7133f0706386f622fddad953ee21fa9aa3c209044b32e9befcac27c1d32 (by decide +kernel)
private lemma c446 : S 638561953 639571903 := k 46 12552 0x2f71329d9df4f138218c92e037e18587e52dfcf382fb89c758277c1d3658e455bf019dce2618f92785bc2a7738fcc1c0ec2d71d5b7d1662 (by decide +kernel)
private lemma c447 : S 639571903 640582513 := k 35 12586 0x454b538fecf08bdab57d455d84de58f3a43d22caec4b67118afd6df14f791770ea4a6caf38b93168581abab1057404440d5db99 (by decide +kernel)
private lemma c448 : S 640582513 641593499 := k 48 12570 0x55196a0f530b62ca7f7725f66484fb8e3dc4e98b111dcfea7ae71f29a00f2006d5b271dd049c00c09d96e37d8586898f599a43704a32e94a (by decide +kernel)
private lemma c449 : S 641593499 642605791 := k 49 12578 0x16de4fdb01db47db7ee12a9918e529115337c5fd47fca71eade64afa8a0e10cd0145f16b8b23f202c4e8a6cc0545b591af7ab6219c79b5192 (by decide +kernel)
private lemma c450 : S 642605791 643618907 := k 31 12624 0x3e7f1bffa062663a1b3cc22f2b8f23e9290715c5fac1f580c6468d7b6418699d0ccb2e1705d461ed7cb3e7cb95efb2ee18c (by decide +kernel)
private lemma c451 : S 643618907 644632727 := k 41 12614 0x1718fbe199a9eb617014d75bc074e55dc3cb250569d1b7115784de1d20ad6dd2efd799917f1b53333464c5977858fa778872c730590e (by decide +kernel)
private lemma c452 : S 644632727 645647441 := k 41 12624 0x137961dfe61289c5b7192d826ec1bd85d53404fa447a858ae5f448b6333a73079ba94f9aa5b22dac04748a8d1f71cea21b215db357c5 (by decide +kernel)
private lemma c453 : S 645647441 646662691 := k 60 12596 0x1699492cdc9259dcaad7b368b9bf9316511ecc7e6707594bb9e1e8850a3d76783f37f9ec06bd5bff6a45086460e5b0a63104091f4deec5cf9d33d36 (by decide +kernel)
private lemma c454 : S 646662691 647678741 := k 87 12552 0xa6e6fc033d1e2c51211ceaf418c8b83ba0da2ac500676c67fe3e71cc519c56561694c0a3f87cae41bf81e4f880dd84add7bc4441ab622ed50196cb6d75f534383 (by decide +kernel)
private lemma c455 : S 647678741 648695753 := k 57 12620 0x5dc925a64745140ef9df51af2ad7414c4f69ee4c402fc88b72b21eb0dfcb4cabc45d634303f5bb8aaaab75925c14b8a55d35bc6fc16863c9ea28a (by decide +kernel)
private lemma c456 : S 648695753 649713619 := k 52 12642 0xfbea0d067ccce4029699edc5392f84e613d96fbb825423415664d094667f71765d67f79e8ef4fc9b6801d02605aa583c8d57fe0b84c6da6ccd (by decide +kernel)
private lemma c457 : S 649713619 650732441 := k 38 12680 0xd82791265ceaf9ec53a57e7063113ecc70f771ec0e3aae36024d99de58c9cf1296fa1a29290c60d2cf3c35b5a15e27a2bc9ef98ba (by decide +kernel)
private lemma c458 : S 650732441 651751663 := k 47 12670 0xb2c1bf5a96e495e4038b76092f6e30deb2d14f10429dc801499751f6b134ccd47113a252251fe7182ed5bfffa22e0d7b3b85fbf85025c91 (by decide +kernel)
private lemma c459 : S 651751663 652771981 := k 31 12714 0x121fe3e6154657bdbf4c5923fea6a56c515ce2f14aafae428b8bc6b1bc959c3fed2f9c13d29a9ca4850ba3948a7857a3011b (by decide +kernel)
private lemma c460 : S 652771981 653793043 := k 60 12666 0x1700a7a892b34aab3113dd2c1cc85e0626a893f46ef4748b002039b8ff0596538b60cb5d2f210a0d5da1f54efe935b926fb28ff4514a227edce0907 (by decide +kernel)
private lemma c461 : S 653793043 654814781 := k 47 12702 0x3b38823560ddd55dad62fd2a5dbbe39f4293c47295b94a4cbfc0b4a1a7595af6a8de777a2daa8a03dc77199b6239f18d4534e07d531deb (by decide +kernel)
private lemma c462 : S 654814781 655837087 := k 62 12682 0x131eba17ab7e47cf96f9adbe7c675b09a77b402c7a33af2a3d08bb2e6ce1204f8d1c311974b5fa24bd00c8bbdcfe6d7ddbbf893f8638d709ef0a0c76 (by decide +kernel)
private lemma c463 : S 655837087 656860499 := k 54 12706 0x1433d292c954f28d9f2e3142ba5a09c5e25a2bb7aca344a1a2bf3d7304fad562ef93e0ddb73e879efb0b1bfe58238c640a20799860cd545e20bd (by decide +kernel)
private lemma c464 : S 656860499 657884779 := k 44 12738 0x16a74bf87ce7378601c42deced7e5bed76701c11b060ddd8d677ae1867bbbbb3efd2cf6eb2a78bfca77fd28a16fdabf09d6a7994b54084 (by decide +kernel)
private lemma c465 : S 657884779 658909877 := k 42 12750 0x9f08539ad51bd4d3651630a25075fc6fbbba9adb585fad21d20a1cf9e2debb5fefff6d71a33a6851b754e2543d074e32dc19bff09e73 (by decide +kernel)
private lemma c466 : S 658909877 659935583 := k 47 12752 0x125a9d2d5692730504f60b888535d117d8bd3e4cf0a52d66cb61bfb281233ad14f1782673a5c093680280b5c991f592cb7adefbfd6070dd3 (by decide +kernel)
private lemma c467 : S 659935583 660962143 := k 46 12762 0x34abd7800a9d0bf20fc2fed0088947950b042c81b494dffcae1b93860285cdbc1b29f4746fcb0178064b19cad2a3d5809bf552b8e94a617 (by decide +kernel)
private lemma c468 : S 660962143 661989569 := k 42 12782 0x835c76a1bcba93d1b7655d370b3d5847cfa61e5d55a2b143d15d5ea86449ef1527340df8f464da2c11c3e6a94520be252a2b28fbf6ef (by decide +kernel)
private lemma c469 : S 661989569 663017983 := k 32 12810 0xafbdfbfad5079fd6d3d6e86feb6b9eecb37f7a77c71e8dbf79f7b5eb6b389461bc4aa0aeb98be63c77232db69bacabcd3f35 (by decide +kernel)
private lemma c470 : S 663017983 664047107 := k 44 12798 0x17c207494e8b3371a35e2b1e8a6714009721162799bdc5b0ee3652d3ce495aaed232a4c14fe206780cd261aafe7189e059631cbfc6eae4 (by decide +kernel)
private lemma c471 : S 664047107 665076857 := k 46 12804 0x3afb2a30049d70d95dafc3785b6326fdc0a6b6afe9ef2656d75554c04ee65349e0d82878355fb3f30302f2a99538662218543a346bf77ff (by decide +kernel)
private lemma c472 : S 665076857 666107461 := k 33 12838 0x9330cf10a8c4437130bd870e9b6b87f9d1ed3a842de8fd45d57ba23f2a7fc09dde33e249d4f445fc35a0a0b0c9efbad95d8d6 (by decide +kernel)
private lemma c473 : S 666107461 667138793 := k 42 12832 0xa241f8adf7a5b2e46bf14060512b1dc15c393907a2ba25043818d6c8238145e6dde5effcafb2051b9b212b80e9c7291c305db01fe821 (by decide +kernel)
private lemma c474 : S 667138793 668171033 := k 45 12834 0xa29ce0c978a11c0d85df7a20fe6a68d631cff611c5c2f8b05d7f1d0faaa5d988ac7e6cf214f3a60cc9bd1aa57cb1f3479a3c474dc9510c (by decide +kernel)
private lemma c475 : S 668171033 669204059 := k 34 12866 0x7b69a288075e83ee2ea5afceb267ac96078bce654815e695196d3d02c403811f969734c699d811ee892828276fa36beaea6283 (by decide +kernel)
private lemma c476 : S 669204059 670237973 := k 48 12850 0x6a8d6c016bb3240e3a436b017e6159dddd2e743de3d91caf37d682a65e7477547738d653228c8001403d0b6ec024c111c39d4d9ee1f77259 (by decide +kernel)
private lemma c477 : S 670237973 671272579 := k 53 12850 0x3a267772cfd399c064688f9ae58998d70e17b2a6795658b1a6c6ecbb9261362eb6d57eeffa9253429492fbde83afc0555ea6d8ab86c94ae4a8f (by decide +kernel)
private lemma c478 : S 671272579 672308177 := k 43 12876 0x31024759048d32e82242ad2ddbde0325a48906dc4cbe960e3cf0499b17d6401a4e5a551da6dfceedbee9e1f2f3bc0bc3184c53a9440bb (by decide +kernel)
private lemma c479 : S 672308177 673344811 := k 27 12922 0x141663a9604f87c22dff1276837006fe3cba47066b759f8d1b982345d2e73bdaabe4fc0f4cfdbd029feb9dd93a05f7b3 (by decide +kernel)
private lemma c480 : S 673344811 674381753 := k 38 12908 0xab67894ca55d03103a2b62eeb09bfe15a960685ad1ccc6de5011d3574c826af232d8de783eac8b0d403155c933e38ffcdb1b81fbf (by decide +kernel)
private lemma c481 : S 674381753 675419293 := k 52 12892 0xcea1683ee93b17c28c0dae4331523269d3c965de4c9ced96ab334d5dad5a73c28a6a6b1431e8c0488299669def6042414b766273def65ef0fd (by decide +kernel)
private lemma c482 : S 675419293 676457953 := k 42 12922 0x5b895b27b355448ce9ce875f8c73bdc728a273ef774a83403bf6f30d77f44dcb5cccc0f4feea07c11675d591f3df86ec53e2ad88f6bb (by decide +kernel)
private lemma c483 : S 676457953 677497369 := k 39 12936 0x5a7edaf813c2504546622937c62bc98696f5d7c2a6320b266a517fa1de3a12e51cb8eae81b0c635af1291f57b2cb608c893d3c8efc (by decide +kernel)
private lemma c484 : S 677497369 678537793 := k 35 12956 0x4c73cd88e7cd546d16005871b0d50f70e9d450d2a6bc63d2d3ea66ae5bfac3899d154d80144e055f90deafaa64e1e82f1a25ae8 (by decide +kernel)
private lemma c485 : S 678537793 679578839 := k 39 12956 0x68f123e71788e9ee8ceb81ccb062f14b0b962c27c2a37f97b82f2deb1d2eef4ae473767a351acc59d1aeb485151062ec71185b5351 (by decide +kernel)
private lemma c486 : S 679578839 680620751 := k 45 12956 0x7eb96f41b33da32833ffbdfb3fd70332213e001d231c4ea2062155a4a0887285d3fffc1b6dd1c4ee4d2fafc28dec5b1a1c039f3bf9c5a8 (by decide +kernel)
private lemma c487 : S 680620751 681663457 := k 32 12990 0xc4dfe7e0dbbefdeb7a99d7fdac4377f67d8adfdbdbfd08eed45629896ea9ccaf8b63ada6f78356dbd597be0305dc83acdf64 (by decide +kernel)
private lemma c488 : S 681663457 682706971 := k 71 12924 0xd887c51d145dbaaa8c3ed5ee8f6f88ab82cc0e4dc3ce1794e1ac47ca54f1117966cc0c8f586e0033155caeb94a0a9d32997c8f9180d0ed12f1f9a8c148f (by decide +kernel)
private lemma c489 : S 682706971 683751449 := k 34 13008 0x707bf60bc4c716d74557020719080d8c9506fbc5fb994de2622443816aed4e2726d6d54a4824ccf992663116c6f3a0069cc79d (by decide +kernel)
private lemma c490 : S 683751449 684796433 := k 34 13016 0x31df798856823fcefe9e563f3b44ea607633e729747f931180dd38aa9c111d97bc8163749341e96a7838d055823db9e762dd1e (by decide +kernel)
private lemma c491 : S 684796433 685842077 := k 48 12998 0x647bed5f7c3f6fc769684ab8a0840fa32992f6bef07cf8057fea90f41be06f0ef6b3532449a1d654aa72de8f36304c663b5d874826bb71da (by decide +kernel)
private lemma c492 : S 685842077 686889019 := k 37 13032 0xd29a7afdef531ea21a672684f1fe632180be3864c30145a764ffcc7e94492699baa9859b99239a07a0ebc4d0f7857b00b7e8f247 (by decide +kernel)
private lemma c493 : S 686889019 687936443 := k 41 13034 0xf30f1be1d74fc8bfacaba29383783e7ea1aeb39f60321d52750555e8348484d83e7ab7647ce3b027b2aa1a2957a2f92aa40c8f6ab10 (by decide +kernel)
private lemma c494 : S 687936443 688984433 := k 40 13044 0x2dbe98601b09efb35d0b6d38c5eb0dd72cf442a11085190479555c22eb783b11a0041ebe68c4b2d47a057a55ee42427a8101ba0a131 (by decide +kernel)
private lemma c495 : S 688984433 690033581 := k 30 13074 0x176af442117574a46fca2f1db548fc20d209aa09fb818d1ff3acea27fb275d5ea7f2ae63e8abe0de7a2878885c880366b32 (by decide +kernel)
private lemma c496 : S 690033581 691083443 := k 46 13054 0x152a7d7cf249ee5d377510377e9588b36636fecf813e02dfa8a3f475b6b6f7d4aaea1d0f11b270027256e4e4837bd9b393c3ac54dd128ae (by decide +kernel)
private lemma c497 : S 691083443 692133989 := k 39 13076 0x6f028cb372f9c2e3d81894cc8315f712ad863bf83b840c1c769bee0d5fc1f5232f7cf58787a07697f85099c83550fd0ef7042364fb (by decide +kernel)
private lemma c498 : S 692133989 693185191 := k 44 13078 0x1432c6a0c41ec31adf10630f174358f4274786e479932268acda3782396487a85160aa376caa2d5e1191d763c656c8a9f55c17f3a1cade (by decide +kernel)
private lemma c499 : S 693185191 694237331 := k 30 13116 0x249be54de444a9954c880324d033347a51642d05376bec709c7492857619c89abef82256ed73052a6f5dc8d7c314560037 (by decide +kernel)
private lemma c500 : S 694237331 695290319 := k 34 13118 0x382127faf9e9fa474abb24f987127b4af938cf141ff3df720c07e23832a1b730b63be6b10eca38b69e8d58e8b78ef17c36b582 (by decide +kernel)
private lemma c501 : S 695290319 696344083 := k 51 13094 0x373f5237b2e2c45d2d1ebff5378061761463dcde1796bddab8ed3cc9d34876cde1dc1a87542298e28f0f5dcf16c235d837e9b3202a87b7f39a (by decide +kernel)
private lemma c502 : S 696344083 697398631 := k 47 13112 0x1391e20232c0df1012e65febac575acc2ba5e38ff4124c4de151dff37f205da4fdf5c3c1e52c8eb7f60daea4b280e00b291cd937f0ea5646 (by decide +kernel)
private lemma c503 : S 697398631 698453801 := k 55 13104 0x58f3ea7c3a2883479ed7ae5c199828d7ab6db9fdfed65d999e24abaef7443035144f337fd50461aeed30e64c2dd77628437d71f95fb5ac953b11 (by decide +kernel)
private lemma c504 : S 698453801 699509669 := k 60 13106 0x1645f9419931f174362ea77773537b77f25b598507b97629965a7d96cb038222d438adf56396a75a0a5bab720c6b4052663e75048473e6f7923b3e2 (by decide +kernel)
private lemma c505 : S 699509669 700566593 := k 47 13140 0xbd11fc799012ee7727dfbd9b560d40669dc245a8edf9878b25621bb6a14bdf99a4bdb30b160e4a02f96e2768ed147ac2cc025bba7f49a3e (by decide +kernel)
private lemma c506 : S 700566593 701624587 := k 49 13146 0x1fb5e273c3048a192a8bdf4843d4f9e42230de996358a4855dfaf279c5f88a152d13cb017f5e3be9fe8f4c1af8805c47b2dccd9d6148791f5 (by decide +kernel)
private lemma c507 : S 701624587 702683131 := k 48 13160 0x4b0cb3219bdd59593ef225b5c948544959fe195a18fee21e028acb6ffd9a34133f30ae5a8f2b0e9ccd953f903e52944941e2e6b26e2b5629 (by decide +kernel)
private lemma c508 : S 702683131 703742407 := k 47 13172 0x118ff4c08e90d071838aa69f2d72f0151ccdaff6164e5c9efe870b221c33538726302b4f45f5b7cb47d9a2706b6d67a988551261e627f180 (by decide +kernel)
private lemma c509 : S 703742407 704802569 := k 52 13170 0x946af862c711d91f0632b5aff16517658a431263e013f64d18c1e02681b18a0047d62250692e6b1be9c9305cf45cf18c632a890ffc9d3856b1 (by decide +kernel)
private lemma c510 : S 704802569 705863659 := k 37 13212 0x928ed5c25d627f517a2cffe0748cef5c262f41d07f2e7e73d3a5945fa9eef46302f5f786cfea1470819e16070a17e0468216611d (by decide +kernel)
private lemma c511 : S 705863659 706925383 := k 51 13194 0x28152d42079df987be03f043cac93d2329b7480acab4e616678caf82bccf77655e1e4b02f575575ea464da72b78d9ac8fc329c9c7edf249130 (by decide +kernel)
private lemma c512 : S 706925383 707988019 := k 49 13206 0x1bcf782e5df8ca3fa42f888c32ef0ec88d6969a91d90a80e79632deb97e82e1d25e383d4ae2325bd1810fb16340f12a7f827ed83e312bf0a6 (by decide +kernel)
private lemma c513 : S 707988019 709051379 := k 49 13218 0x210208f012c2699b4d0c8c936da1188cff6d8e594a5ab72070acf3438c2fcde1c0f34ca3816248e16d55b504244bbe1321314e925cdb29b70 (by decide +kernel)
private lemma c514 : S 709051379 710115691 := k 37 13250 0x15e43472c5e5095233806353c4e4c4fbe04d359916628d8d5b68e5c61af2581b58e801c76b76131830b85089e5396e75fe89e62dc (by decide +kernel)
private lemma c515 : S 710115691 711180413 := k 41 13252 0x183c12c1bfdb5c8a2bee8d6418877928db10539686de736fe12690293e34c7ff5c38bdebc29c009f1456180b61e6ba76c08937a75cb1 (by decide +kernel)
private lemma c516 : S 711180413 712246159 := k 45 13254 0x9f3ef09f7fdaaf33bf7965a801c7603fd414ab958b68fc6b7ce9dd8d88e7926496d497900ba26f3a5a445d87a46eb6eda96cd3bd38e529 (by decide +kernel)
private lemma c517 : S 712246159 713312713 := k 32 13290 0xdfbdfc51efaef9ec57bca73ce1c3a3649abc67de76765f735b9a7b076652dbfbc06ea9c6e96bbed266b3a6ef59c69a0756ce (by decide +kernel)
private lemma c518 : S 713312713 714380243 := k 31 13304 0xd97cd6e0c1ed2b02a17cde237a295592e926a7a18c4a207609de5f2d27da304357ba38ffec1356a884d60904be57c051ac5 (by decide +kernel)
private lemma c519 : S 714380243 715448159 := k 55 13264 0x578f37f05235e46b6ee716adac36c64687d9eae23059b15bd82c2e03f2b4d45be70d0bd4deb8769237ba038cbb0ea0d6708d39a84a1f60461e90 (by decide +kernel)
private lemma c520 : S 715448159 716516963 := k 50 13286 0x9e8e86f187b375ee174a5507345facb634b8734b9d3f269db65441d03ca1fd724b0cffea4ede012e538fa79e45b621008bf323924d1c8bff5 (by decide +kernel)
private lemma c521 : S 716516963 717586447 := k 37 13320 0x106cb2f549fdd583dd10d6782f4d55e88d43dc5dfa3cfd4fe32b27668a24981092817197bb241a0c90b4f7543e4fbd8ba3d5e7bfa (by decide +kernel)
private lemma c522 : S 717586447 718657171 := k 41 13320 0x124b604290fe5416f639d67b5f5ce61896f722d0409a16cf878aff081409a7f9c2a35959f127b75a67e9a4794b4b8707631750216332 (by decide +kernel)
private lemma c523 : S 718657171 719728601 := k 68 13280 0x5487a6a4e12412f95b22777828fd5a7301d007a5714d29a5a37344f1ae51d407d438777debff02f219bfe21fc95485eed123b59ad65cd75d245e1be64f (by decide +kernel)
private lemma c524 : S 719728601 720800513 := k 74 13276 0x1af9fc0be86eb87c8052e9d85f4d234d99eabe54285ebb1b6ec0ae042fec108fb4df1230e8437c788d1ada49ac797c4ffb49c4ac5b465cdfc5ce775a508b9 (by decide +kernel)
private lemma c525 : S 720800513 721873433 := k 60 13316 0x1514df154d1d5837db957f198f94a8bf020bb0c95dfa91b9e26b6b51160f6a3348391d12e5017e3d921c9de024b1af55757a77630dc7928c36fa532 (by decide +kernel)
private lemma c526 : S 721873433 722947039 := k 51 13340 0x1d4f74c2c190f68f863b50b6b1f5031e439968a215df87eebefb89fa14771292cc0d55549c66ecb27b5b07351db2207a3cbc93e33368eb27c9 (by decide +kernel)
private lemma c527 : S 722947039 724021471 := k 44 13368 0x1aec586dcdbeda76cae863e8c3b0b1b8821ad6ddb10850255bfb23cf0fe991edd0aa150b9d1446007ee5dd6f374b5259d3a6bcbf66e23f (by decide +kernel)
private lemma c528 : S 724021471 725097007 := k 33 13400 0x9f2be0fcaa0ccd332369ba00332463c26ef5046caf9b4808802f383bca51281f0a4921d1199414ab587ce99833a1a8a51d0e8 (by decide +kernel)
private lemma c529 : S 725097007 726173197 := k 40 13396 0x2bdafa7e26c691066f7b45567f50bd4b3e77c237237d2168d7274d463779355e80e596a1438c59fb0d5341e5761d95ac316f88b94dc (by decide +kernel)
private lemma c530 : S 726173197 727250261 := k 36 13412 0x2fea18e0222b08497c2f3f143c379345ffb26cf8369778e09674b1dc1d915fcf64c98b0ce716a40723602e66004de02763a02e8f (by decide +kernel)
private lemma c531 : S 727250261 728327819 := k 64 13364 0xefeef4fb5fa1f7febeeffa2cb35d7fbfafb8e2cb38f3def9d38e66f7bfb8fbbfa6cfdcc8af9efbfb4b32c3dbf3bb9ef1e68f38cb2eb0ef8eddea9038 (by decide +kernel)
private lemma c532 : S 728327819 729406331 := k 41 13420 0x12f6d76a883e83da944ca489d74b24f17f878f813fa74a6a6d483499b20be696d928792fe80ca80f39c55eecaafe41a4f608f9ab3610 (by decide +kernel)
private lemma c533 : S 729406331 730485713 := k 37 13440 0x181917293f8ad2aee343fff5d29a4d9c826096e17f6bc82395121d69adece8a0d8ab4a9a23096d023ec5d70b416da176fc94d7a33 (by decide +kernel)
private lemma c534 : S 730485713 731565841 := k 43 13440 0x3f571fecb215e4d2138731e8d1d90ae18a3b68ba5521f37f1fe7cfe64666a57e910d7e7258d20ace1850052f9571f4fcb65332be601ae (by decide +kernel)
private lemma c535 : S 731565841 732646709 := k 49 13436 0x1a46002c3ff0a85965e67366310fc42a996f5c64a98dbe6a4aff25f13c622e18e839e303bfda0164fd2cd89409869b6411799b3b8e3612c22 (by decide +kernel)
private lemma c536 : S 732646709 733728287 := k 52 13440 0xc885b78e90e4a39b076dd8e1afaf44ad0f10e061bc7f02a30244b1afb33081b0e12097b78faf95dc6fe1337edffb1b104e0c0a76b93a652c16 (by decide +kernel)
private lemma c537 : S 733728287 734811151 := k 33 13488 0x6bce8d943fad330b2b5b7b75a1ca0695c21278a9d1ae77ccaedc12861e643051c1a7cd75c56d1b160dc1bfb363f6d7ecd0638 (by decide +kernel)
private lemma c538 : S 734811151 735894697 := k 36 13492 0x279e1e7c0b66acb5d98de237892f14f3be9cad2a691fb615d6733796204b641d8baa89fd630823df2a740e57e3e68dcd88e09bef (by decide +kernel)
private lemma c539 : S 735894697 736978751 := k 62 13452 0xef9b48dbc2b55fc147b78a2adb667f972c368bc5ab8fe5db980001bb17427d4d57b8688082f7b6d24338d58678a5c2e3b84894538ceeea834633fd4 (by decide +kernel)
private lemma c540 : S 736978751 738063713 := k 38 13510 0xe1244f6621f0db86acff038844addaee907088e3b91061f6107b53f613990ef943283195fa07bad43cecfda6f38d6929a1d0c0ebb (by decide +kernel)
private lemma c541 : S 738063713 739149253 := k 47 13500 0x12e0d9b1b6cd3d3f51004844fec466a40006e6aa527f31a0d9f23fd56ce920f789ed2566375fa4acaef8648dbe857106b74afb027181410a (by decide +kernel)
private lemma c542 : S 739149253 740235707 := k 43 13518 0x3dda2163351868987a1b2048e435220ff14756cbccb59638750d770b6ae805001b11d6a359d33f27e44ac15fa4eba3d95fc501c360395 (by decide +kernel)
private lemma c543 : S 740235707 741323161 := k 38 13540 0xd226bb7bc1f1c9a30152c2b155fb7faa622883bb0656fd6c483954f14a09361c474f92d5efa787237d5eb279bf13c421c688690c9 (by decide +kernel)
private lemma c544 : S 741323161 742411259 := k 45 13536 0x8ce5c6715643de1ddfb1b315e1b2a91926eba2848b920381611a42db04968e780531cfba3cfe5a49808cf2b7dc2200b67e6e8b5531ace9 (by decide +kernel)
private lemma c545 : S 742411259 743500073 := k 40 13554 0x2d8b68faf1af0d71c34599f03e4ca0d9fcda4ece8c58fde11a01836ee8e91097d334ed0d5903258cab0e2d66ce05f7f5e29a6f9a399 (by decide +kernel)
private lemma c546 : S 743500073 744589873 := k 37 13572 0x1abd444c3399f328f681b049d2a981d59fb16dc3ef77943ca329e0b88a5758020a5ca7607c1c0e8b873e4e8d2e2253dcb4652abc0 (by decide +kernel)
private lemma c547 : S 744589873 745680233 := k 42 13570 0xa16536fbe839ebf8d7d111e931a4a6052e765feec860a5a74c91d1bab61c7bc5ff22712bc1e29097adffc28bf04684754f56fa367207 (by decide +kernel)
private lemma c548 : S 745680233 746771621 := k 37 13590 0x1ae2f2ef46dbed2e246a1e63a96f67d5f2db0262889fb246ed52398cc7921277dd96e93c35713e23fe033b84c2b15c91b08aebca6 (by decide +kernel)
private lemma c549 : S 746771621 747863419 := k 52 13568 0x105dd382b6cec343b4cd8beca027a0cb2ee900d1177aed06fae2eb0f11516f5410293042d5f4cd5452098a58da6c87f687cdb6a4e1b2eb0193c (by decide +kernel)
private lemma c550 : S 747863419 748956587 := k 32 13620 0xd9aab9ebdcd7f1ed33dcf4bddf7a59be71274adacf7d9aec0caf6afe307acbe92caf1c2cb1badb7ae623c6630fd6370deb78 (by decide +kernel)
private lemma c551 : S 748956587 750050359 := k 49 13596 0x240938fb7a2470eceffacee67206e0827b6a177c4a69931bc6ff1c8718470e57bcdd0ce69f259e5a4abcaea34d2602905bc61e15393bcc356 (by decide +kernel)
private lemma c552 : S 750050359 751144861 := k 42 13620 0x9712426aad3be824996667954a2dd8f58e31cd35dff7b2f5d5e48226e2945fd41af9615b8658f04562f003c329e99f5827fff12ab07c (by decide +kernel)
private lemma c553 : S 751144861 752240149 := k 46 13622 0x2d9fb0a9c91ae5f0e10f24c332611d177b1f72f82ef59cab3dd9faf483386982699e050cbd7077cd3acacefa1d014283f18466a7a5288c6 (by decide +kernel)
private lemma c554 : S 752240149 753336371 := k 45 13634 0x7768597fd516e51eab1de7390b9a89a9c0da71405163d8adc1460c9af0d2761dcf061f7c1b70837e2e0202597468ec6958caeac941fe2b (by decide +kernel)
private lemma c555 : S 753336371 754433369 := k 42 13650 0x923e805b772aada6abef758dcf2ba71e1f462fbd6a6ef6f3b151ba5e30df64f4906aaa9ea3fafd644a6e98a2ff9778cdeb7922e21af0 (by decide +kernel)
private lemma c556 : S 754433369 755530999 := k 55 13634 0x408a82a72383de2b3a512feb1cce6545454b70fd787e5dc5def4e3b3e1bcb8ff0499a8866cb1189e6d30a18052ccf7f7762102e1956d4dea9ed5 (by decide +kernel)
private lemma c557 : S 755530999 756629329 := k 49 13656 0x24237052c1ce6c14624570c821e361f67e3fb9c22b2410505574b07863c9de4d7221674ebaf9e5b364da8f8f24ac9bb254486f297007303ed (by decide +kernel)
private lemma c558 : S 756629329 757728457 := k 58 13648 0x12db97f479c41eb5994516eb55ab2a36cbae49537ae98d1d6812cd4cbef96cd97a6f3c60634bcd5f05fcd5d66a82326317bd53f398b23c1317a4bb (by decide +kernel)
private lemma c559 : S 757728457 758828347 := k 49 13674 0x1ba3d94d832d4c6e7ca8a170c309fe940f878aa3b892c397a9e6f93981b0ee142da75e62bcea20a954a9110ec9fc93bbc862ca1779ea2e2a9 (by decide +kernel)
private lemma c560 : S 758828347 759929299 := k 38 13710 0xde325faed6ecdef309da9cfd186fb368a411ae5778111bbbadbdb615cad70392553e8c9c6b48f37d822da05bb0f795cb0fcd6412f (by decide +kernel)
private lemma c561 : S 759929299 761031001 := k 50 13692 0xb5c59be224529f079fb9b957de974dacc88d86bd937847d9da1ccaddbcf6badf715f5a038ebe9008b0e4f87f1b6b5e784b331dfaf0ba48a03 (by decide +kernel)
private lemma c562 : S 761031001 762133517 := k 48 13710 0x6f19b54b8f11e4c0fd1b8cec64aad28c88aebfa344046e86a6da6abdb9bdba637494f5810f923b38fc98db8ecc1e9bfbe5839b7d0b389219 (by decide +kernel)
private lemma c563 : S 762133517 763237009 := k 32 13750 0xd5b32cf7f9c7cf9e72d39c298d377c4679be531ab5b39e6dbc9df7186293c414b4ea569c798d667bbd733cd010d67149ee71 (by decide +kernel)
private lemma c564 : S 763237009 764340971 := k 37 13750 0x198e701807b5fec90edb8c7e6c17beadbda37aa92c2cfe97e476c7f18c5af5a114e45a76bb8c43fdef005a438678bc250f6665cf1 (by decide +kernel)
private lemma c565 : S 764340971 765445997 := k 47 13740 0x13c0e7486f719313dd3956c85d47b87edb36515fc6f09f2b884f45f8c16f4594e56440e4447bdbc3b9b22c58fcac3b08ae5fa32ff5d295b1 (by decide +kernel)
private lemma c566 : S 765445997 766551557 := k 50 13744 0x9f5d0e74e66d877af5f951d37f8a4181f6233ea53916bf16a8a4ff6718a8025486359da5ba18f7d8ff6e5f0b58ee1d30f7414e074167cb176 (by decide +kernel)
private lemma c567 : S 766551557 767658013 := k 38 13778 0xc96d986c05089d98a255f7224fb95fded8bc9d61541861b63505345832ebffc81541791c471fdf5da7b41bd5e469339ce48a57d4f (by decide +kernel)
private lemma c568 : S 767658013 768765199 := k 38 13788 0xe18430adc32adc4920a2e9d5d7d53c6ef60fff6a8948e32754f4b51c931160e61da34a3abdfbc57b10c7db8585c3b1a61fb156269 (by decide +kernel)
private lemma c569 : S 768765199 769873289 := k 56 13762 0x17fcd90267dcf4bd3140b47c15afe1847db31677dfa615f081dd4eb02a4c360ed013330f51182d5c30b695ec400e2778e1ccbe6599bdb8f381bbd (by decide +kernel)
private lemma c570 : S 769873289 770982097 := k 46 13790 0x3af2e9c4514447dcf00d168ad0fedaa1ef63621682ee565fbe6462ab56ed339506cf812cf0a9349ee4269989ee1f0edfe89e3ba32fe3b71 (by decide +kernel)
private lemma c571 : S 770982097 772091849 := k 41 13812 0xecc3712cb7be213a6f97aa7309b582513d98112e53e904eb38459dc94409e6045b223eefd6467f45e9a7af008ccb82f4250c44bcd8c (by decide +kernel)
private lemma c572 : S 772091849 773202487 := k 37 13830 0xdd415a6ff4f4d9a16a0a0afaa5591bf1dfaa9658db97ec303e9471a50e7574242cdd25830d049219a336aed0cc34cace18b96597 (by decide +kernel)
private lemma c573 : S 773202487 774313697 := k 42 13830 0x5dbb8786acef903772ad50982ed23280b588c1b088aec679b6ff7a9e29666db7915e306e947add12480cf7deb11b0a6f89a836c45dae (by decide +kernel)
private lemma c574 : S 774313697 775425899 := k 41 13842 0xc70343d89e75e8295ba659af96457d955d6bcb0873f088c5b3b9782dd7967fb64e4685c89f9bccb30e48ff2ec325f7962b5d86d1275 (by decide +kernel)
private lemma c575 : S 775425899 776538853 := k 41 13850 0x1b49b72900b5e8fe75f36d3f2055e443a8db009a954fdfa36b75b68e6edbe0443252f0cc33fe018465470786c8a182e0dbe85371f6d (by decide +kernel)
private lemma c576 : S 776538853 777652669 := k 47 13850 0x705737247720e889f258432993e82bc63a495b556877a55fa7f91037a0104a5a21cb01769391397693d69b31b9955ad1eb6ce1a6f6a502 (by decide +kernel)
private lemma c577 : S 777652669 778767329 := k 34 13884 0x7cb868fa503b9f2f50653b8dee5e1b572b3ca13c671de9df30df879f56552a1236400f4acbc31a16824dd9eb8f51ec429fce23 (by decide +kernel)
private lemma c578 : S 778767329 779882399 := k 46 13872 0x18670423b03e1a95b09362a89ab87f9e2f4a17cf3bdd7aa25464f5845905fe92c5154c3e3b34c76f431f0fa77c123818b345508f311c976 (by decide +kernel)
private lemma c579 : S 779882399 780998657 := k 39 13896 0x68a6013860ddefbb6a0206e4ea01793f1d24362d181b9ee84e4835031f0905f7043a656a26beb45266eb4e8fb51a14ff27b713bc73 (by decide +kernel)
private lemma c580 : S 780998657 782115371 := k 63 13856 0x488c2422a28025fbc3536a043357a81600654052548b3dfdb19d488552978ba293cae3ee8f20a9571e537d6e7ce6d75052e82bf1fa7d3da1c3e086e3 (by decide +kernel)
private lemma c581 : S 782115371 783232811 := k 53 13888 0x4ad867a24e834a8f12d59c91f31f86978b0276a3cd8f09aa87944930a525f890d6021d7b0eb62fc03542f7348307a6eb3bc6d3e8353843de3f8 (by decide +kernel)
private lemma c582 : S 783232811 784351303 := k 32 13940 0xaab16bfb5f7775be797ff761ded753c75b12d4e2d6b4ee8335d65f91cd9ae6edadc6d71d91be620fe2637d694f9c40a96afa (by decide +kernel)
private lemma c583 : S 784351303 785470381 := k 42 13930 0xa6b1d322bc0fbb898ec33ef47f7b55c1b633722cbd6ef3dee9afa59de5801d11bf3efe1e79c3712214e51370a699d5efdbcb15f57e69 (by decide +kernel)
private lemma c584 : S 785470381 786590687 := k 39 13946 0x4b22d4b0902999d4a78f5c207e6898bfe10ea9d1df94ecc631295688decddd116dbfc37aeae403849ce738fdd3b77efa067401718b (by decide +kernel)
private lemma c585 : S 786590687 787711469 := k 43 13948 0x3c97af7ae6e64ba4f5cc993b61655e1045e56c8c324923f16217109420b0b92393effdb74758e12fe5e72238dd813a9d1236ff98caa45 (by decide +kernel)
private lemma c586 : S 787711469 788832991 := k 58 13926 0xeef0fee90f6fc0f576726b3afb81ecbac3769339562a0819ac2c4d54c8b123c69d182221e593341ef9064bb3687f16ad7a9acdab746e78d2eb1ed (by decide +kernel)
private lemma c587 : S 788832991 789955583 := k 55 13944 0x5117818217b1645164c2873018421d0e8670d0cb787c9f65faee5a366499da2c5bc5413931c4359c794dd6c8b4416082e8d4c975cdbb07abed36 (by decide +kernel)
private lemma c588 : S 789955583 791078861 := k 45 13974 0x7b1cd891da215d2577b86eb718d119869abb632f2478764eb242a88aa0efad6d7099f07b2d81aa52e7c7fe50c366d6c6c753a78dddd0eb (by decide +kernel)
private lemma c589 : S 791078861 792202729 := k 56 13962 0xd4af4e98f7f8e65cf2c29d9eb6c8817798fb28f20f2ab3f1d13ec6cbf7f33c5eb144993ab48d15a9aa105315a75aa76e854b23ab55e877722fc2 (by decide +kernel)
private lemma c590 : S 792202729 793327721 := k 49 13986 0x1c70f8cde18e3bca3d14aa9676b96da8ff74d77f6f81437e9c988922b507bbe1491f864262f30fda530be5cb8fe8f33820d73a867e79a6580 (by decide +kernel)
private lemma c591 : S 793327721 794453497 := k 34 14022 0x68f0d215af0652208084b4eb4f3e3fcf2c986a10b8655ff4a4087f5c38456faef8738bd95be4cdc5f28ef45c1ac6647f8b6926 (by decide +kernel)
private lemma c592 : S 794453497 795580493 := k 33 14038 0xb5b7ed11cc42140d69f81d41cf90067c05fd623a9282145d3fbfba3e8a366203de0f83c6368a6518496fe79ad190bdef4c1fa (by decide +kernel)
private lemma c593 : S 795580493 796707629 := k 52 14010 0xc3aa912bd6ba8d9d206696fa730a5fb73a43823ad3c89236636dbeba4a5e8b575ac9b863505f4586be5b517f8b8e7f80567e6fdc080bba951d (by decide +kernel)
private lemma c594 : S 796707629 797835301 := k 40 14042 0x3599e02d38e04d0ba7636478a11dc836ef8b9e676f4a0369fe2ecd30e8928513d907766ff3e57010b57604a77f0424455fb71ea4d7b (by decide +kernel)
private lemma c595 : S 797835301 798964261 := k 35 14062 0x49ff7ee0d6e8813209bf2ece4da416d3165f27048c5c8e47d6441023028ba857db654de2cdf83a2b1fd64c801800c62c5312756 (by decide +kernel)
private lemma c596 : S 798964261 800094233 := k 36 14072 0x1da781904c87bd933c6516a08f8b5affc5f99d2c640b415d67aa1107530a7a1de252fbe69279ce7cf569d78b65b68b7d3d5e78c4 (by decide +kernel)
private lemma c597 : S 800094233 801224483 := k 55 14044 0x5b0050fad0a0f88b6d1aa5a2da5b9d7702df8aae71a6361c02269bb05ec047eb33bd127f6fb21f31bee4e51873320be274712ee774562796b3ef (by decide +kernel)
private lemma c598 : S 801224483 802355669 := k 38 14088 0xafa8d3637650b94d8ed3daddd990395df449bd7e361aa68d0928daef086cd1ac366c092e4072568131f309f8e42c9e9e1beba09be (by decide +kernel)
private lemma c599 : S 802355669 803487899 := k 32 14110 0x90bd4cfbb5fdb9c9b4b9dd399f67b9e7a2d0fb59e6e7ddcfb97eb17ddb58cc38533a70c0b9b25b99ce9bbd4c0eb5ac1b66ba (by decide +kernel)
private lemma c600 : S 803487899 804620441 := k 88 14008 0x1963bee26379406f7212695acdb5611409832445746864bd89186b583ac4faedfa9db27f198011ebedb2a551e1e179b14ba6c76a970705ea798e762fcb40047242 (by decide +kernel)
private lemma c601 : S 804620441 805754119 := k 43 14108 0x443c316247b2b3b6d32f043f3cb05e16a77d6672afc76d40a94de3a6528eff06d41195fe5b7806ad401deddb2dd65e7d07615a695e773 (by decide +kernel)
private lemma c602 : S 805754119 806888633 := k 47 14110 0x133bfcf417ef6606ef884b234763363aecd4804235a38a4f68f86063112532327a435dc9359b913437b24e7dea567a44096ad8862b5ad609 (by decide +kernel)
private lemma c603 : S 806888633 808023947 := k 42 14128 0xa1dbc90eb5c1a861dcb8fc26d2d044f1d6ee2dea3e1d05b6215b7d351ea93a04281fda1b4ceaa2ee6befbd3def0b12b7ebe8a8be0851 (by decide +kernel)
private lemma c604 : S 808023947 809159983 := k 42 14140 0x7ea62b7e7d365e69a4bf21f2ca33e7aa5b00dc46f93776797dbfa1254d156c2825078ef0431d1d140722d88a046e46c843f6fb15984a (by decide +kernel)
private lemma c605 : S 809159983 810297017 := k 34 14166 0x42b8a9d8d5af4f728f2079d63b722bf4530766e5f160ab59a0cf01d6e6a88d39ccf985b8bb9bcda0ab067a2e2a49cb7de545fb (by decide +kernel)
private lemma c606 : S 810297017 811434511 := k 59 14124 0x61bfd5800825df45d377b03ea94b8a26678c7f57f4e8fb09732a7ab96038dec21be3a38d81d2031be904401b5a92f47a1b6860332978ebfbdd83cf (by decide +kernel)
private lemma c607 : S 811434511 812572823 := k 59 14136 0x41d72af330c33c0dde2fc2e15807770f154e4f65f0370d780fff6a45617576320ddf949feb0b877547587cef7d323a144687154fe5525e389fa2c0 (by decide +kernel)
private lemma c608 : S 812572823 813712201 := k 40 14184 0x22f2680af68bc347a3c4f929e4c5c89c9ed271253229ae4e2e2ba1ab841bc94d040484d7156817f46d8941b6df5a414c5a0724cd9cd (by decide +kernel)
private lemma c609 : S 813712201 814852151 := k 54 14166 0x14e5f8048fc5ef5875150d125174c294104745485c874f67cd89af3adbefc360287060498745cddd0e293479076ab4a89f7ae3b90b6fae695683 (by decide +kernel)
private lemma c610 : S 814852151 815993099 := k 41 14202 0x1254c8d6bbd2f3e48c86196ffb947de02106612326b5766e5cce4cd9f5bc8d95550903671f27e30737e024f1393e61d10eae4636b912 (by decide +kernel)
private lemma c611 : S 815993099 817134679 := k 42 14206 0x960106e7e1442b691ae09a2183efd81d7a1af281e980004e2db26cee546546c8f2e048ad552a59078a0eb72248318e2f12f4206ad7d0 (by decide +kernel)
private lemma c612 : S 817134679 818277101 := k 33 14238 0x3125f8253d27dde37d0209155b1c30757b6d688973ae39ac5e28b9f89683c6f11cc7073bae4b516d671e3a03133106fb1325b (by decide +kernel)
private lemma c613 : S 818277101 819420271 := k 51 14212 0x30ccb68dcce2317ed6a5a5cd1b28487424df8ed39c43293810aa43979d825c4644298da2db78d8940c021c4eed93593224ef13de95feb9c403 (by decide +kernel)
private lemma c614 : S 819420271 820564159 := k 90 14144 0xa2e76782db5580c58ce5e376276831e5bba73df1557cfcd51b1aa6791b22c69fee6289ce2f93525a83e68b65330bfe3b92ed626bb916b1058fd2f089adf14c5f60 (by decide +kernel)
private lemma c615 : S 820564159 821708851 := k 50 14232 0xb50e36bab0c7e329dca515dbf104c75a9febce0526872f8c29feed8ceb7a4a6f3f2fcefd22563ef20898517207d6bfa71c510e1a650009b02 (by decide +kernel)
private lemma c616 : S 821708851 822854567 := k 54 14234 0x101d84615e85c55a01a08226c6be1fd1524eaa0347c6341620d011fd8cb63a420c586689342f7e9f5eb6b6cdafe5c5c91dd3b49c20a7381f2001 (by decide +kernel)
private lemma c617 : S 822854567 824001001 := k 55 14244 0x5ae8e9f0918a565acc1e7d358e1fece4b70645da42793f6a2c18c224d981f85905b3646609821ecc22f95b051804f556cb4076ee05d241491fef (by decide +kernel)
private lemma c618 : S 824001001 825148343 := k 64 14234 0xf6deacefeffbfbafbb77bfbeef3dfbe78378d7ee77e3befeef2b7dcbee78e37a6dfbbdfcefacfbf7b9b6eb9efda72ec0eb5cebef85f8e78d7adbad75 (by decide +kernel)
private lemma c619 : S 825148343 826296439 := k 34 14304 0x4b171a7d7ca3d92bb964da04dc3c76f09a31885a24f612b47bde26b7d7e7ea66430e5d4fa9d0aba5f4b363eaa4623512862cc8 (by decide +kernel)
private lemma c620 : S 826296439 827445547 := k 28 14328 0x15c795d347fd07a17b9cf626432e532e4197ff0794803b17a6646e08106bfaf3690073a59ff4dc903d168922c554b9145 (by decide +kernel)
private lemma c621 : S 827445547 828595093 := k 53 14286 0x3cf8b42da72c042248a011822eada08013ff488ef0ed0d4d85d954723505f77673e2489eefb6f8090a4c0c877f04b5159ef3e0e9f8382392901 (by decide +kernel)
private lemma c622 : S 828595093 829745437 := k 50 14304 0xa5c329058f4001ba7cef4aaed12939ea262ebbbd9625bd02add73ed2b013812aff4040e92ac2bd59b6676f13a554e81510cc55853dc012c70 (by decide +kernel)
private lemma c623 : S 829745437 830896393 := k 50 14314 0x9516eccbd4d379f83c475822ec5df0de1bcbb6cb6dddfb32b52e3c8c4399b175d6f0ea62325fd31a2fd57c476bf4d05981ed118e372cf7bf2 (by decide +kernel)
private lemma c624 : S 830896393 832048351 := k 56 14310 0x179272fe042e9258d676a7b4393134d80c95f24cced29eb33015b1527f8b7d3cff0e608ad6b48d6a019abefb5f889dabc2dfa3c7ba0f1f9f45a47 (by decide +kernel)
private lemma c625 : S 832048351 833201273 := k 67 14298 0x2006daa70cf7d3e36811a65d1415ce5c45dcfbbfc4464c4de9798ca541653bf4ceb2fb1f0aee3012b6793fc2d8d5cda1d9028474e1ec0f133a730f4961 (by decide +kernel)
private lemma c626 : S 833201273 834355219 := k 34 14376 0x737807fb063405093565827cc0c54ad64e1db1f4ab2ffe2070d4cd65717e903b9549fa30f8adc60289608fb7d5894b8eb963c5 (by decide +kernel)
private lemma c627 : S 834355219 835509959 := k 45 14364 0x9afa42de4665a0e55c55fa373a4b373a69599caa16a508e3b3ab68e1ff452ad86ff90c236d97b673d9b9182968da156ffc10a8dc762cda (by decide +kernel)
private lemma c628 : S 835509959 836665163 := k 33 14398 0xa051f724e4ee4d6a37bff9c5840ac4436eec4047384caa6080722c3bd32d3dba59ac4fd9c3d63d612a59f6dcb3c244431cdf2 (by decide +kernel)
private lemma c629 : S 836665163 837821381 := k 43 14388 0x440cd424ee7b606b8bc04c34ed223e90145e6771a44ee42ae6322e5a94fcc09a06001107c0aa1586688ba4d68ff9607e650afa7269cbb (by decide +kernel)
private lemma c630 : S 837821381 838977827 := k 42 14398 0x9332466153d33cecba60592e9c18c3bdc999df02fd87769e83e72502cd68303f9ebcc8a419de05cd1cdba842b6eabe639933453fb310 (by decide +kernel)
private lemma c631 : S 838977827 840135479 := k 59 14376 0x5e4332dadeb0c2814d470f4beedb73f75365c991670bcfb07aa2642a95324fca2d3c43147016294ca96e5911581999ade6aebaafcdd51709e69a0e (by decide +kernel)
private lemma c632 : S 840135479 841294189 := k 28 14448 0xdbbcc5ae1ff7035d2dd5b2ba1ba30f39a7890ef8ccfad2386557a554f58ee07dea659cd060b8a3977bb68c83977ce902 (by decide +kernel)
private lemma c633 : S 841294189 842453621 := k 58 14398 0x18de7cbc6154d81b30fc75c335df1e035196efb4dedda13ab42abb4b5525867dfadf332131c3b189a9f4e6d7f79ea59715a2d5403762804ca26792 (by decide +kernel)
private lemma c634 : S 842453621 843613613 := k 41 14440 0x18468fe9db51f40ad68e0762322e8ca34d9e0ae501c2e69b11cb04b3e4ba5558fe93afdc6a0c5229d2bccc989d645d980ce5baf3620c (by decide +kernel)
private lemma c635 : S 843613613 844774531 := k 37 14460 0xb68a8cebddf5ddc806162b6da1f988891cc852393af82efad80a1cff00b05b569dc44b20afca965e10bee4286e34725b50403ecb (by decide +kernel)
private lemma c636 : S 844774531 845936363 := k 37 14470 0x1ab43cd8c8f028bc715b819a91a27d7643b840978bbac926d2c2c086a36d6dcdb1387109ddd758ba367d7107982c57cc9733b7d8c (by decide +kernel)
private lemma c637 : S 845936363 847098881 := k 29 14496 0xf3ee574842adf539004ca9c277f1d8498ac068507ff7ce0f0f70f5a77e3da18f2f060219952b18628351b1d23f16abc33 (by decide +kernel)
private lemma c638 : S 847098881 848262071 := k 48 14468 0x5eb9cebbc94eebbfb047dfdf7780792f34f7daf94cb104c8d8cb4054cfcc223933c7246748ffef8fc9ac366626423c4f590c848cf9ceceda (by decide +kernel)
private lemma c639 : S 848262071 849426251 := k 42 14490 0x8dcb24968591307e06ce9e7a436bd2f105ae3dd8a8e22fb397e38c5fb299c12803fa2a1426515695e5a2e077f68ccdb57a10394e0dfa (by decide +kernel)
private lemma c640 : S 849426251 850591057 := k 36 14512 0x16cadee3262391442a0dede2f4e4eb4d96115733067e06e0fc2a779ebb25e5cff94d5476bd9d5f6e2634b60cd429017f7b3c2b1d (by decide +kernel)
private lemma c641 : S 850591057 851756657 := k 53 14488 0x3007a136faa65faef497e9ace692515c7384cb4334e9c5c5d6d1567e4b14ab0f4faf75e2054aad71c48308d89e66eff77af26a57c4bc270d698 (by decide +kernel)
private lemma c642 : S 851756657 852922717 := k 72 14460 0x14a5ae3976f4adc773151462d140ed86c73bdf3df67f49c6587f06db8b7497959e4145340066e325676ac7cef71272d5feaae6e9aaf89e5edae8329787a1 (by decide +kernel)
private lemma c643 : S 852922717 854089849 := k 42 14530 0xa6f824ceef1c5dccb08326051a170562df294fd52cf384fca0483864d4cea5122a781bbc6b7ecf71b2a508aab861a76a96ab7be760af (by decide +kernel)
private lemma c644 : S 854089849 855257723 := k 38 14548 0xe28dd92eb4af50d883e1b80a413e76bce6c38761bf9603eaa14c6759c3be624ea7054cc8a216eafd7fa627a23bca9b40a0d666f95 (by decide +kernel)
private lemma c645 : S 855257723 856426271 := k 39 14556 0x6fd468632bc19795a5c584ad32a9ed72d642e50bd18591bb66e3fd148674f39d3a2a17082f3a90bce915bf6d1d841a48fed02cf39a (by decide +kernel)
private lemma c646 : S 856426271 857596111 := k 40 14562 0x3168b462c397df5521d70101ec4649c82a3a22e7aeda63234764e0b9545ac04b1a9932c09121d2dfe2c70233804dcc39bb9b017a6e2 (by decide +kernel)
private lemma c647 : S 857596111 858766583 := k 33 14586 0xa8a44d39dbc00636667841488e244241e058c658fd43dd37203e4a32a17598a511a7b11369e4a6cff706e9d6f5d896c6f97a4 (by decide +kernel)
private lemma c648 : S 858766583 859937641 := k 58 14548 0x12e31d576bb87ac39bcd4a25899e026247b66219bc1686fd218bcc3651cb8048981b2e6296848e39de38b7a9132cce9ffb7f3e90b5a7cf4f1882d3 (by decide +kernel)
private lemma c649 : S 859937641 861109651 := k 43 14588 0x3e07f6894fa04099a1d9c2c69a5fcfd740e4603a3f58276b0032bfb7a01e81a846c91fe10bc83383f09cb9756a29596bebccf90eee9cf (by decide +kernel)
private lemma c650 : S 861109651 862282331 := k 61 14562 0x521ea1f7c34ce4e32e78bdc1d9cd1d8838f15a6015a22cdc97c61cd8f180f6cbbac4f44fffd52a7c79a3adee4b7e201cf4951bbca64bbe9f2ed5d80 (by decide +kernel)
private lemma c651 : S 862282331 863455987 := k 41 14610 0x14be871fa99040f5d0761b8d988fed1f968992e3032803869841459d8467401ddf4258b22453c1425e77d8b80b0fe73e72aa636e827c (by decide +kernel)
private lemma c652 : S 863455987 864630593 := k 46 14610 0x3ac2429cc03a7b0eb15945a670342a8a895733faaf59ed3a094439d052db8578803f2b13c15666d3b567039e1171ed36755f91d012e752f (by decide +kernel)
private lemma c653 : S 864630593 865805819 := k 48 14618 0x57981b5e15186bdb9031b0b7509af4e65f57fa982629ba4f66507fc1baacbe4065fa8411d0826cdd4d09caf15b91dc530332c0182c0da191 (by decide +kernel)
private lemma c654 : S 865805819 866981597 := k 39 14646 0x6c15af70d48ffa47a405b98cec5eb9e195e8863b560bfa0c6de6d82f0b2aed0cc6aab71c2c171f8237f8036a1d87c38918b9805e87 (by decide +kernel)
private lemma c655 : S 866981597 868158521 := k 28 14676 0x17ee7e29d2cd18f69523da71092219976e3313cd49a4b807d269a270a6d74a916a52c50b510c865e225229b346547c433 (by decide +kernel)
private lemma c656 : S 868158521 869336183 := k 59 14626 0x615a2f146769d581f288d086731f57b13f00338f8419185e222eace8294f09c56ac6a0cb84a5b27f426a8e71fd6d68dc9ffdf9bd19494328d4d093 (by decide +kernel)
private lemma c657 : S 869336183 870514423 := k 44 14664 0xba79353da0d7209c3ea0b73978e2f75a9967b5844fe0331a48e684284dfe84f63227b1dc4ef9ae31c583f3aba27587a334edd35a23652 (by decide +kernel)
private lemma c658 : S 870514423 871693897 := k 41 14680 0xc5e7c84e0ad22ae5a42153ffaf0217f940664280098d55d3ee688720b2a953ba21084fa4685b800149613d647f07aa42a4a177de4a1 (by decide +kernel)
private lemma c659 : S 871693897 872873783 := k 37 14700 0x115bf19f41155ae0301c134daf21df7ef7e2ab5489917399de41801d54288e343715d80d5e0c5cba8d5015ff480d04983d1fba5ab (by decide +kernel)
private lemma c660 : S 872873783 874054529 := k 56 14672 0x16bc3287fcb44fed618fc682fa770125966470f20d73aca1affd7b32666ed38d971dc19e75ea25cde9f69d597f1e9e152eb30b9ef43dd7b854e31 (by decide +kernel)
private lemma c661 : S 874054529 875236009 := k 38 14716 0x66109780af42c4350bdf01ea807854cc8b1f69180537a153872b8e8f05a64c6b65170cf9eaee7909c7aaa978b21705cc68bd09e69 (by decide +kernel)
private lemma c662 : S 875236009 876418313 := k 45 14714 0x71309666dd635fdeb16f2d8c552d9cb7212ff94dbe2204c298c895a9ac8515da6de02d6e5a87155200ea0a319c5284e8992d9bb0982a5c (by decide +kernel)
private lemma c663 : S 876418313 877601479 := k 45 14722 0x8d182166f411fea222d174d0a2bd6357ec4a336c819dffb51a986cf89f241b960168abcc03ce2d8919908d5c96c8c4eb5915130055d9cb (by decide +kernel)
private lemma c664 : S 877601479 878785591 := k 46 14730 0x30a3cf4c48bb3559d136efdf3f689b1bcad7349633ef48e464d9798c24f734d8812ed2a28bbddd1e2f4a19fc7795f34390ed9953cb400e4 (by decide +kernel)
private lemma c665 : S 878785591 879970523 := k 36 14762 0x2fbd48e4fc0822e650fb0c1f47b5b5866e0e03b3b47f5074dd13d8d1b899f352f4cff198f8c515f09cf7451d5eee97fbc9f27e05 (by decide +kernel)
private lemma c666 : S 879970523 881156131 := k 47 14750 0xaf24a9dc9fb936e4a16a996c9f69c4695679d581f9d01109bf50b452685487cf449177fd0be4aa8df2f71c9e5ff86a51a9bec1b591f71bc (by decide +kernel)
private lemma c667 : S 881156131 882342649 := k 51 14750 0x116831f27a74ec22abc0bd1a287927d3db990f6ad2043ea8356261a625bfab76e0daf9ea36c3a29e713c43ec31fc7d31d5d83c0ccb66c01c1 (by decide +kernel)
private lemma c668 : S 882342649 883530071 := k 39 14786 0x70cbf1ff5ffff6fc8f794ea09caea057eb35c1e7a372acc45e0e7a6af9a22bbb557bd6d0e11176ed4d1942abe3defb7f92131e6033 (by decide +kernel)
private lemma c669 : S 883530071 884718173 := k 45 14784 0x90cb482a183d3a90f3887161391c337d2600b29e7f0acccfc2a90ca9dc46519735f0d92279877a6ccf28a715d3f7fcf77dc747f84e53b3 (by decide +kernel)
private lemma c670 : S 884718173 885906887 := k 40 14802 0x31ea4611d4832a92a965748d0a5700750930ec9871a59aa8aa10800dc1b8235c2e77ede286f0cd90febfc6fce547e3c699448931fa3 (by decide +kernel)
private lemma c671 : S 885906887 887096773 := k 35 14824 0x457ca6dd49307fef824cc13357aa4042afdc7dfa7658af1739d80a78f7a84b5e2c0bcb1bfaae4cd574354f37d32a4c1a4ec1cb1 (by decide +kernel)
private lemma c672 : S 887096773 888287189 := k 37 14828 0x15cf771e0d4fb77f2b9c694c1afad8f032cd538ef072584011bea94354e7e606822926243d6fcbf8ceeb4c78b97ef0167b01c8ffc (by decide +kernel)
private lemma c673 : S 888287189 889478627 := k 29 14854 0xe77aa776cddc0ed3fc7071c65a8957e6f84fecc385a78b25c7cd52456780b5d5ce4a60cbc632dd6f6fd8b86046fbf79bf (by decide +kernel)
private lemma c674 : S 889478627 890670559 := k 38 14846 0xa75c9cdb221d2754a62ac04a3bb1d5a9284618d9558999c1ecbff004c9358f7dc0de34c25445bccd9c49e867e21ba142698058649 (by decide +kernel)
private lemma c675 : S 890670559 891863407 := k 46 14840 0x2e3eb53c8dcdd5d6c138519dbcd6e2d424d8bb9879a5b5e36bd6baea6eefbf00b06a240336ad5c857d31007283d73cc6dd007eba2b72bf3 (by decide +kernel)
private lemma c676 : S 891863407 893056799 := k 58 14826 0x124f136019b944bf529c57ada66617891571780b96acf062591f3659372ddd242b52a97de639321b2fd100a6335a83601f5ed3ff45951ab8c4eee2 (by decide +kernel)
private lemma c677 : S 893056799 894251191 := k 36 14880 0x2ea8a3759a200bcc901d5ae8186d62ab6530b54ca57e1cbed74cefd9e61e7ea343b85c9e7ef5f2bc1d3583bbce0db563cc406fcb (by decide +kernel)
private lemma c678 : S 894251191 895446463 := k 32 14898 0xff551cd75fedbc80993b7f7fd07f56f6a5997bd1dfa6e576d2ecb95c4ab5be37cc1ae3e62fbe3951cea7b1eb9ba9b4cde1fb (by decide +kernel)
private lemma c679 : S 895446463 896642689 := k 47 14878 0x13aa343cb64358d6f7c318ed0e3ad919a801c92e513e4d37a74332eec188423910b34bcf0ce6b83d6aad862f1a2e3c2c6c14c161350c2d9f (by decide +kernel)
private lemma c680 : S 896642689 897839321 := k 43 14896 0x37b05191d208fd4e46dfe33b270f1cdd0ea815e6e9e520f4a642e441885c23ca27d9b7da84087b55d50faee4d7f5961c37621a8694046 (by decide +kernel)
private lemma c681 : S 897839321 899037157 := k 56 14882 0x1278a94988f59949a26d0847d6ad177705c492e628437506e2fba5c168f3e2c98f90040d2df7d963c0cfa3fdf2e17121b1065f9e5ea3c7eed17a0 (by decide +kernel)
private lemma c682 : S 899037157 900235733 := k 43 14916 0x3173e7534e14ab21b0295b7422f7dfd9ecf1ed8561ceb28acc741828e7e7b83aa06b9c9c089e7006c8749cc2328bab106d9135b6087a4 (by decide +kernel)
private lemma c683 : S 900235733 901434823 := k 55 14904 0x511f132dce2c9e2f27894feb2f73c7502afabaaa7a89eec762872a9ad5d844ce46c36f484a4f5de0dccb6160c36b1516bf8fabbbf3a409bc396f (by decide +kernel)
private lemma c684 : S 901434823 902634917 := k 47 14928 0x117ced87c4a6353e91983aea00644d265750b0237583524119812be3f450c80222b28113164d7b9d55b963aa74c4c5b840528a58dc1bfffb (by decide +kernel)
private lemma c685 : S 902634917 903835571 := k 50 14930 0xaa92a3427ee5500f3294e79a428e56a811864dc4064a97a9a82962bc4a65c2ccc7317814302a9e8990c49a751730fdf981b4cee83c3ee600c (by decide +kernel)
private lemma c686 : S 903835571 905037103 := k 45 14952 0x116e4ccb2bd04dd1e48476ac97480f8af06e1df5b74c0274b962bc7af767ea276f0c041adea83728741344298748c8413d4bf36e3d7986 (by decide +kernel)
private lemma c687 : S 905037103 906239693 := k 28 14998 0xe93fbbe40371835a8263b258901c2d23459a297128ca7dc1e9bd3ef96c3f333f45507bbb563e66bbf20052f7c4681a2c (by decide +kernel)
private lemma c688 : S 906239693 907442593 := k 56 14950 0x171ef7b948ae83710849ea0451d12be1df767b32c009d6cee56351a7c89688466bb49717c906c0d85bc07fc6fd15db93e7f9b1fefa1a360c4342b (by decide +kernel)
private lemma c689 : S 907442593 908646527 := k 46 14982 0x2f3dc33ba319508299060663a5d38a195b338883dd50a38fac7cfdddb5cc089e77c2502e02bb4cef966fa7678516a4045a3cad1253e5ea3 (by decide +kernel)
private lemma c690 : S 908646527 909851401 := k 38 15008 0xdddd5ff98ad4c4f2ea54d058af9b6bd58b4f511ce9e09fb7fa5471155313a2031525416afac851f7018d37a616bc47c92a29c018b (by decide +kernel)
private lemma c691 : S 909851401 911057003 := k 39 15016 0x48843198753fe1df9eba98d5647d050665e87793b0679188ad60ce73ed7293dde446abb68c203dc2e650c3445a1f50c3a04ef53bf7 (by decide +kernel)
private lemma c692 : S 911057003 912263393 := k 55 14994 0x5431f7c21bf2e7d3b93c4fce6e1d5f53da9f51078eb4c53d12dc156d8b2f970d91549f6c4d7b1115f518b8d0c1b57a129c494b889b2243e72659 (by decide +kernel)
private lemma c693 : S 912263393 913470713 := k 31 15050 0x12dd811f48a2e5f2dc50cf673a170f8912bc6b028a653f6157512d21efbffac2a6ebc4ff8ac588ee7a29ea6103a31bdaee14 (by decide +kernel)
private lemma c694 : S 913470713 914678663 := k 34 15054 0x6482d5fec5027a8aaa24774d2410a29552593deaf1fe0e4f9516ef647d86ed72e797473eaaf713c31891972aed7fe51cbeaf5c (by decide +kernel)
private lemma c695 : S 914678663 915887363 := k 37 15060 0xb8ea123b671f1048ea9e5ea894e39d581cea946d0df4a5c8f61e0f64bd5bfc52aeb71f4c074d9d55066e609838eab5ac7de834f2 (by decide +kernel)
private lemma c696 : S 915887363 917096749 := k 54 15034 0x1486fa94ca1da96bef67b73070f35b7ab6ad797090cc5315b4c7ace8c65a52e824e1c222d76939aa11b7048b8165ff15058c09dcd51c0dcf5f91 (by decide +kernel)
private lemma c697 : S 917096749 918307193 := k 52 15050 0xed14b019921b491fba96145d496fef29367b4719a08a3cb612f681710a6e06c37652cf5806effc19a40aef3f00ec3b0e388e3849e12096daf0 (by decide +kernel)
private lemma c698 : S 918307193 919518451 := k 49 15066 0x24182cea9f82e4cc92c50c6c6b52b36b68a57d834792ecdb5d39c3c3fa952f54f61b6ff8481ce84df84760050f9d74c17a07a0c60c4b1ddcd (by decide +kernel)
private lemma c699 : S 919518451 920730331 := k 36 15102 0x2cc0f5e82be86347bd1b5449e2d1720498dc0494eea3d06305dc714d1fc5a11d24d46baf4b9a6f1949b04e43ac3a1fb5e4553a9a (by decide +kernel)
private lemma c700 : S 920730331 921943223 := k 51 15080 0x3744b4f9fc92328413b44d04e8b68f683c1153b336d2f55656dcb6b2ae8a892c125c4dae9a011c6ae95b244b8c29837f1477ba6aa853ac7212 (by decide +kernel)
private lemma c701 : S 921943223 923156789 := k 34 15124 0x774c87a36034090087c7e745d0b622ddaa04593d0faa0eb3a6c5ce9bc1f68e770d4e5bdbdb3058cab8befb4bbdc69370993f72 (by decide +kernel)
private lemma c702 : S 923156789 924371101 := k 52 15100 0xb3f06881874c06864f06bfeecfc6fc5cb47741999282bef519a7faa068390b87b442445a174ceef902c4315cf9a8a55e0eccc5e146e5cfae78 (by decide +kernel)
private lemma c703 : S 924371101 925586443 := k 51 15110 0x375ef08c53aa8c2e00fe635e00057130c5997aff07b5ab8f8a716f5118f97978875fd160694cd2f8423c238f38ac4a07d33dd93f45db076117 (by decide +kernel)
private lemma c704 : S 925586443 926802299 := k 43 15136 0x24a40de8a87375057312fd7eaae1d284185f7e6eea018a283178ae41c658f8b6d986ea131fc227a231cfe764cf03a0a2d3a2c8c32981c (by decide +kernel)
private lemma c705 : S 926802299 928019161 := k 44 15144 0x1a3d86376d0e4e18fac61b8a45a5c757ed2ef27e07c8f0c61c562b877aaa5b1d2bad7233e3babb524f760aa423591e9d18219547359730 (by decide +kernel)
private lemma c706 : S 928019161 929236771 := k 38 15166 0xc6004c37b5fdbf9b7c8a651a3e925018fb090518a4419e16540fb61a2460e054c5ec377d24bffe3a3f5921cfebd8a2561ef2eba21 (by decide +kernel)
private lemma c707 : S 929236771 930455093 := k 56 15142 0x164008e374624569995de11fe34a00e4a433089250e53215d2ef539b380d78b3d2f557f5bcc42bfc7910ca6d2b08ecc9d2e72c2fa543c5bf33688 (by decide +kernel)
private lemma c708 : S 930455093 931674353 := k 43 15176 0x3c83fd57e3c811cb80f85968344af05885fbcb6ab4cc7d253120798eb4624349beca1d8a4334e655c0fbb79c2cd8f02a2087e7655e074 (by decide +kernel)
private lemma c709 : S 931674353 932894531 := k 50 15172 0xb1c967d1d883b0878119faa643ce2a1cd5661504abc68de6888fbbbf3e9385be3204d94a74422fabccd705bd81e2c5d987b82426b59120a56 (by decide +kernel)
private lemma c710 : S 932894531 934115393 := k 27 15230 0x11d0a160a7af357e42630e42e33f7e8181421c00ec23eb954b56c24c07153df936248f5ee2dec5f680dd23e53cb871b7 (by decide +kernel)
private lemma c711 : S 934115393 935336803 := k 48 15198 0x552b37070069e73956a88c4031f7586829b30ba01c1e49a1e38d279d319bc982faaf54c36c85bd3990312b2498e4534db49c00370608d874 (by decide +kernel)
private lemma c712 : S 935336803 936559243 := k 59 15186 0x61493e2a344d99003ca2289fffe516b304ea71ef6a9f684aae9b21ce411bf5659da2f6a7879b94ee1685de2656381d1050763eb7e04f8d5edf9122 (by decide +kernel)
private lemma c713 : S 936559243 937782319 := k 40 15234 0x31eaec089aff588335b8579c2e2465065def7dffd78c19388e2fa0cbc75750bb972d1d9130661d8f62735201e19709415e7019a3220 (by decide +kernel)
private lemma c714 : S 937782319 939006421 := k 42 15238 0x8d36c3e983849aba8313d819af1bb3ad729fd449e09855220619def301877d853797690c63b5111cc28d0567443ad35c3ddfc78d1806 (by decide +kernel)
private lemma c715 : S 939006421 940231157 := k 42 15250 0x7340b7f6cb567e36771bf271f992318649b7674f8a165061731f9f83819c5f246dc02efb1c31355cb47e70e5108190892a081eba7744 (by decide +kernel)
private lemma c716 : S 940231157 941456743 := k 42 15258 0x9637e84dc25fc45719a72174759195314a1b6f3c66c49188d567816968a61d7a5fa54e4969fa1da7daa4d7257559accd88b47c36f413 (by decide +kernel)
private lemma c717 : S 941456743 942683363 := k 41 15272 0x182ccca0628e8bd3e801e13e1a99f03acdaf3daebb87344e7dc1ad73ef866234e2ccc452401621b89a2f86442b210eae2caa3e3c4516 (by decide +kernel)
private lemma c718 : S 942683363 943910801 := k 31 15300 0xbb748add1d3f70aa562993eec597473bf84b7a190184f11caba2f9d27a31f454b562ca52c6f27e95b92cb5adb8e2db46037 (by decide +kernel)
private lemma c719 : S 943910801 945138577 := k 47 15280 0x11defb467a77a067b1120750105600fa6400db4d1cdee1aaaf9cc1afb34d956e5a32bab23d70365e561550b25201d9e03a1269bf032cad16 (by decide +kernel)
private lemma c720 : S 945138577 946367363 := k 59 15266 0x578dc961f07cae6f2560c65630676126712fb727360eb6aebd9aacf0a200a5f968e3345b39c675e40733da505cd5457f6c31965a7a3c25425c85d7 (by decide +kernel)
private lemma c721 : S 946367363 947596697 := k 45 15302 0xa2ec84916e39ef1673e02e8a1795089f6471cf6d38073439b1e4af9abeeb98659bbf6b6b8cd0d74e78cd2a2d7ed13acec27666867f17bf (by decide +kernel)
private lemma c722 : S 947596697 948827333 := k 30 15342 0xdffb025543d67d152dbc774c5576efa69afa9b2b129ccc7fb956392ead4fe715e548d5c18de5ed8e3198e75b6181662fba (by decide +kernel)
private lemma c723 : S 948827333 950058323 := k 40 15332 0x32c459d97a4a70f74c88bd6896c1b6246e0c4771b7bb3dac24e696cbd45b17a1fccfba7df02e699f7c099323e186d59f391dc08f1c0 (by decide +kernel)
private lemma c724 : S 950058323 951290407 := k 47 15328 0x12489de3ecb24abfa564399ba46cf9862e4827973c88130b417a1deffbf7f54117fcf2ba0ef88015748ca21a2eda27b36dad3b23ae18dc4e (by decide +kernel)
private lemma c725 : S 951290407 952523249 := k 42 15348 0x9ebf51a957a5cd0d7e6873f024859a1508c0e53a6812d1098bf7b7ce5ff1337176ef7884bb6b562efb288a4bfb97ffce7f5de6a5bdda (by decide +kernel)
private lemma c726 : S 952523249 953757113 := k 26 15390 0xd246514e93e93f4c9e5da8c90c7714b8077261f844b8bf7457e3995bee7f3fab601ed0e423c89907ea5128d805f306 (by decide +kernel)
private lemma c727 : S 953757113 954991253 := k 45 15362 0x899930a83390a699813d3ee666853d13b2d5dc24804141bde726abbe04f056e566c3bc8090e233d02adbd6ee3142f501e962d458893136 (by decide +kernel)
private lemma c728 : S 954991253 956226143 := k 42 15378 0x9e29f380f2bba99214bb04d519e6ad2ebe869bfbf68dc17486af0509d5f9e78a87388751647d3ea0274ede174d5b035f4edd93d1128c (by decide +kernel)
private lemma c729 : S 956226143 957461833 := k 47 15380 0x14325f5ee701c5a3d05ad325b92066cf6327cbb4ceb3a9c7793a3ce3cecacdc60e90038165f9b56dc5d32a97f2c7224e45c9e2cc8df4d207 (by decide +kernel)
private lemma c730 : S 957461833 958698451 := k 51 15382 0x2fd91e3c3cd4649fead966917ee643d7404493972afcd3b02f458258ac78c57aa178a1c38897f47d42fd7e904151abe360c549feb74165e909 (by decide +kernel)
private lemma c731 : S 958698451 959935997 := k 39 15414 0x5a8733df213c6da65c195ed7d0e5694c9cd958f9a5199992c0baf225b53fd6fdb2d42b3eb351658b34814674fd7a5d2f48ad893c9d (by decide +kernel)
private lemma c732 : S 959935997 961174219 := k 56 15390 0xc7153c2eca096dfb3108dc7f9149824bd4cc9d472f4dea8e0de21ca14f7cffe84e9ee6c69be7e35d152362dcd9f06176c7eb8a65cea8d6ff17cd (by decide +kernel)
private lemma c733 : S 961174219 962413433 := k 40 15432 0x31ec3a880ca9ad81e1b1c6afd18bb5b337760ba26d933ed7065e64745dce120b9d390df4b72dd53c55d9c79a6ab894b6993e72f67ba (by decide +kernel)
private lemma c734 : S 962413433 963653407 := k 40 15444 0x3345acd2b49e1c340067098d1b797f565e93f1400c8d854266918ffdbd858c5850ad56357559224edde018424c48eb418385e683ba4 (by decide +kernel)
private lemma c735 : S 963653407 964894237 := k 46 15438 0x12505c77fc376b4e58be1b9ea005893bc14b6eb491e2567c1d9ddb763dec52aee95a80f5e31dc11fa7ce7d03b525d99ce11b59eeea0612 (by decide +kernel)
private lemma c736 : S 964894237 966135487 := k 48 15446 0x68257710689471187a4ccc6a02c0881687cb20cb8f728e3205385c7db9f31237e2f8307cecf5a8a8b552379e37d88af9576f0fc4780fd21e (by decide +kernel)
private lemma c737 : S 966135487 967377643 := k 49 15456 0x2420c47d270720295e37c4a917f1acbccfb23876bfd64c72d4e6ce68d58a87682d30b61e7b28786d04ef52d5e0a0e3914ba37e2bb97906c36 (by decide +kernel)
private lemma c738 : S 967377643 968620621 := k 47 15468 0x1496b47863ba9e699c288c998989722c171d201b45647c9b563e2a8d5c8cd44374a27c8c07ee276a84fb87e366f5c6526ea0c304e80f9773 (by decide +kernel)
private lemma c739 : S 968620621 969864521 := k 33 15506 0xb5d65367c43516e494009296632d9b0a1b9a8f23d76cc210dac164cb8a80160f0784be2bea73ff690bd0e6d8111d2b451d30e (by decide +kernel)
private lemma c740 : S 969864521 971109311 := k 52 15480 0x10395dcf736b1cffa751649bf4b9a0aa49f149e0baaec47a75a4128bd4cc20237a9bea967c701fd7fe75e7e7866e038975c5e67b5120c9a16d4 (by decide +kernel)
private lemma c741 : S 971109311 972354619 := k 59 15474 0x6193ace226dc2422de0d4a6c4b58cf86793105b86b533ee8721963003adf5da9e175d3274f738483623ff60f65358d9e783078159aa13d0c6ca0fa (by decide +kernel)
private lemma c742 : S 972354619 973601023 := k 37 15528 0x1241ed03b7fdaf7627a7f67144133276defadb3cd3b71a84ba2c6bb427a457cc6fc08a45c368b02be53818e624864507c0f3b97ee (by decide +kernel)
private lemma c743 : S 973601023 974848037 := k 49 15514 0x179e6e987f71f2447673cbeeecc805338039aba25dd497f296e495147c52d7aafaceac1df1c592cbff2e460c636169f19a7b78fcc4f3a9c13 (by decide +kernel)
private lemma c744 : S 974848037 976096109 := k 54 15514 0x12dd7ca3d72dddc2d6484fbade23898b4adf4cd9faca909a772a6d32671926f9c80ecaaaa78bebd2fcfec45deee40b69abf34582a9938f6ab44b (by decide +kernel)
private lemma c745 : S 976096109 977345081 := k 37 15558 0x1a4b3717aafb484d9cc1e894dccb73f02826658bafa569c4b1400e2f85d7f56ed7b7c5482714f03f9158130ecc2c1f385bdadcc4a (by decide +kernel)
private lemma c746 : S 977345081 978594733 := k 33 15574 0x85a7bb46321105ec824828c41328f2e54d13700dd093381bd580b59be6b65f7491a2423f65cab9ff1365f8d7c98ee12d0bf8a (by decide +kernel)
private lemma c747 : S 978594733 979845059 := k 42 15570 0xa6fe71d45fdbaa38d7f4eb1319184a9c427b07db6b7b81e954f30138ad25aef7cfa11095a4d960d2e93c9f031c2998d083b66714f3bd (by decide +kernel)
private lemma c748 : S 979845059 981095977 := k 50 15562 0x8d8ac97294fd991d24fcde0ae48d3e65757ad80e505f675e00602bbcbc4a3d443e80092fa465ec9bbf5c996d910012667ad8b194e99bab54f (by decide +kernel)
private lemma c749 : S 981095977 982347859 := k 54 15564 0x8d5e38f6a4f5aae057a5bcf2ce2903e21a2049cc67c54288066c6894cd4bc32e58e11ef8f2436b8969682044db8e122ad95bb50bd5a01a930c0 (by decide +kernel)
private lemma c750 : S 982347859 983600591 := k 41 15600 0x15bf00a4a2d4c10ddf62590b4e69abc41ca5c3ff17e65881107d7b8b44ef05cebb8f0817053d5a8e9f446a1d2c158adfbd33d0bfb7f6 (by decide +kernel)
private lemma c751 : S 983600591 984854021 := k 40 15612 0x3474588379d4ddb4b74c8f416b1e3b69da9aca3422efa897e5273b40b3aeb99eb55b96b1fc6e04d248fc9ea8e06421a48bf3989b031 (by decide +kernel)
private lemma c752 : S 984854021 986108023 := k 49 15600 0x18cc0dabe3f6702630f5f440b85b599b767367db8ec95d58ffda2bf5f091da3e8992e04466e88a0a68bef2639c0d3c4f4a52583386b566f39 (by decide +kernel)
private lemma c753 : S 986108023 987362993 := k 57 15598 0x5f7184e739b68316f21dbcdc3a8b2b5457b0f400a1db98df819c51aa5cd23be7f12a8f81d9924ec220333b6b16e0852945590ba63ea8128f9cf4d (by decide +kernel)
private lemma c754 : S 987362993 988618999 := k 52 15618 0xfb83444f677d5a80906d82e04142880433a2a5053e18522a4afc5155bea88fc92a4b981055c700ce9c0209e89ad4c6291575dd1efacc9cc687 (by decide +kernel)
private lemma c755 : S 988618999 989875441 := k 67 15594 0x25381c142902ef8405667c2bd8ef4376880bbd5e19751b4a0352a983a25a317173d0bff7bed2f9c4110de01305b7b8c962012a5426ab870d9cbb5b8813 (by decide +kernel)
private lemma c756 : S 989875441 991132981 := k 54 15634 0x1486e102b6e6061819e37e266a99ed121a65f214a329b040f93102ebee2e38b47ac536735f5dbf076ea9db9b3f859acfd020dc885220329398d5 (by decide +kernel)
private lemma c757 : S 991132981 992391611 := k 37 15678 0xddeb3c81b93e1f37fbb4ebaf7608ced827994ea5e090c8fdf21a10798dc20c6369b31a44c36b9a39d44c976841f889ad8efd6e97 (by decide +kernel)
private lemma c758 : S 992391611 993650747 := k 60 15642 0x1451a9d566b51670421ab600c8a55c9b1c5d3b0a479b6cbf348791338ba41add1c5851301531d1b2da4a71c8ca743717b2909bd6e6e6b89f1f5bd9c (by decide +kernel)
private lemma c759 : S 993650747 994910773 := k 35 15702 0x3973d24e6fc31babaf65e2f04852f6f7e2dbbc8fcf8511029e206b4b7302cea3bcc2e90bc33fe6b30d59082f664445bd70ab3af (by decide +kernel)
private lemma c760 : S 994910773 996171599 := k 33 15716 0x440939c05530f3587a64b4ebdc76f2849b41f75bc7b6143115e7927346fb00818083c03bbad6eb99dc368725d0c0f27d18fcd (by decide +kernel)
private lemma c761 : S 996171599 997432783 := k 55 15680 0x4ee6763fd0f0fb679e8cc303078594f139da3ee592699bc681bcd7a6061c1f48739a008435efb991c2d1b59b47f390a6d9b26ab7c89cfd60c9f0 (by decide +kernel)
private lemma c762 : S 997432783 998694821 := k 40 15720 0x31e8a604db183479ee2f415e869a92a0c9ed6ba5252b902c4282096a5f7886c3da3a56f9b3a6d0ebc65de41ce64807506680fea8a89 (by decide +kernel)
private lemma c763 : S 998694821 999957779 := k 49 15714 0xdb59959011ff3f7da0a2455b4d706be6dfc04ccbbb7b9a1712e6c188ba6608b385c895cd623db5b4b58bfcbaff54b9cda3dce8256b614c37 (by decide +kernel)
private lemma c764 : S 999957779 1001221751 := k 38 15746 0xae00022f227ac7f53fd11ff76aa5dd433c61dfb549f4d09511093a840205f84024d5fb2e5b9c937d64aace8126e24ecd744b4c364 (by decide +kernel)
private lemma c765 : S 1001221751 1002486143 := k 68 15696 0x728f069e1f9e5327b17771f78fd7b815c551d15f2d88cbd6eecfb4e9a9aacdee28b7e176b7e8fb0b31c02f917da1e7d8b2f61241f4a7eccc7e9a0e350f (by decide +kernel)
private lemma c766 : S 1002486143 1003751743 := k 35 15772 0x3e247da0bf2434e35f75909e56fb2e5c30bf6e49a9721a52b4b25c2609978f437d75decfd609414ab47c2dacd871897e730fe40 (by decide +kernel)
private lemma c767 : S 1003751743 1005018241 := k 35 15782 0x4e4089c1ed9b9ed5c9e4364a2627d8983c6b790910cb3ceaf45f07507b6b222c16e54edd094c01ca79ae94f0c34c681d1772e83 (by decide +kernel)
private lemma c768 : S 1005018241 1006285597 := k 49 15762 0x156447f43fb37287682cb64965fb0bbe9d5aafd7d508f29ff915c1121d194276dba97ab04b7f776de1d730f18929cd6c1da1b16c47f1f45de (by decide +kernel)
private lemma c769 : S 1006285597 1007553383 := k 64 15744 0xcb6ffff76d79ebeaceebff339fea3ecf3d33f38db6eb6f38b775f9f3def9e7cf78f2ecbcea4cf3638df3776eb5cf6f2eef6e71c39479eb5033de6d32 (by decide +kernel)
private lemma c770 : S 1007553383 1008822203 := k 30 15820 0x11309f9af358ebbb31c3e9df9962c56ec0ec1811af2d8e3898808e7135ca2eb2c4f2f24a295c9a79f55d8462e016e203d1b (by decide +kernel)
private lemma c771 : S 1008822203 1010091647 := k 52 15788 0xfa61016db2f9025b6ddd3105c96f1e07c7751e8b3460cc6585a5308ae88145f333147a10c8015037242a7175d6a242073e3d923ada6e8eeae2 (by decide +kernel)
private lemma c772 : S 1010091647 1011361711 := k 37 15828 0x165dc6a529882642a37cfef66a342576346f3f3f71f360ae9099bb3b6702e2df6777cff3d13529b09ac014e1f28e4f1cea477e81c (by decide +kernel)
private lemma c773 : S 1011361711 1012632479 := k 69 15774 0x18ecc04c84175e99fc8cab07790a3997ce2b377c38c17f1c9b1d8572c671c753959dcecab8ea439c9818cec1209a9fd3476d9726fd045f607732639725c (by decide +kernel)
private lemma c774 : S 1012632479 1013904169 := k 38 15846 0xcbf6fe72f86d9cd0b2e61bfa7de1ff9e23e3b43f391fd7827093ba35a6c474eab0c868498ec88b38e57e2e685955878afae5bb502 (by decide +kernel)
private lemma c775 : S 1013904169 1015177157 := k 40 15852 0x31967e39f5ebc7df84eb185f3c116ecc903a89f026e9a64aca5dd3df9a532383709d923cc701efd25f1961cb7d9e6e346c437dcdcc7 (by decide +kernel)
private lemma c776 : S 1015177157 1016450629 := k 33 15876 0xb506ca4477c2d31984820625e7dc357e67e45a7f9963f759de121232a5400fa0692086b67530c3f1d1a51a8350bacf22be3e0 (by decide +kernel)
private lemma c777 : S 1016450629 1017725081 := k 34 15882 0x7401d12fd47f7bbcc88fa9d72a6cf36d53bf472276406d2e46589371a0a2f3f6c66eef2df84450304c0d954a02f9a818c6300b (by decide +kernel)
private lemma c778 : S 1017725081 1019000131 := k 51 15860 0x342db4c08583184912c538ef49dc967bbdca7f9dd0a9690fee42fb6692628d129238787bfbb60f99f39c3583c4bb58070b377d34bb1d9f8581 (by decide +kernel)
private lemma c779 : S 1019000131 1020276031 := k 36 15900 0x28e2042fd8316c43d7146450adb3137b9b6da2c4927723ebd59e98ba2fa529b6ec50ca6c282848420d074f9e3922d208a5aee91a (by decide +kernel)
private lemma c780 : S 1020276031 1021552531 := k 52 15876 0x8d3a12bbf741214c157f52a2ac418b3fc2e784f15e4564e28cff20bdfea25e945a88df4bb358575275865064c5f9f9b57f7038e1c242f7dea9 (by decide +kernel)
private lemma c781 : S 1021552531 1022830091 := k 46 15900 0x32b73f7b9be7ba8ee4e1d2b4689db4ac2da0c18a9a492b549e4003264847e9299c18a0687bc4d0a360b404f42584c2c4ad8505d542622f4 (by decide +kernel)
private lemma c782 : S 1022830091 1024108367 := k 43 15916 0x4173b9e2f0313f7c08d78ce0cfac92c98a6c97c10c8a4706a811d8eb6db31b0f13804b8a086390c3c8603888f3d4a03980c3eda29997e (by decide +kernel)
private lemma c783 : S 1024108367 1025387443 := k 60 15892 0x174ba005640e044a403d5eeeb54c67eda843951e5003ce01b4176519bd4c39fceb998ae63d400faa439a3882a84df9eb91ceff9e557c2add8fe1553 (by decide +kernel)
private lemma c784 : S 1025387443 1026667391 := k 51 15920 0x30ddae27fe6524ecc2165251952b82aa8acfbf7fed0d7a7a22c31ac582a391bcd82e56404934a4bb93ba7d7d9189e0a6961a7a295ca293eb6a (by decide +kernel)
private lemma c785 : S 1026667391 1027947929 := k 54 15924 0x114b78342467330eb108760d1d64c50ed438474151d15f489fdcf04bda95531dbdbd30bb602db8ef715b8bb9ce6ed851fed41a2dadaa9c30e0f9 (by decide +kernel)
private lemma c786 : S 1027947929 1029229609 := k 35 15972 0x3973fda56331378186fd87cc2008cfb9a713ee23b88ccead5e899fc2123511d2ff9b3e512e261d176fdefe2b41d8e7414ad04ea (by decide +kernel)
private lemma c787 : S 1029229609 1030511969 := k 36 15978 0x17fec78332a235dd7153728b5e7658f52c8cfdc3bfe18dd45a5d4703a2348224d7bba8b5360bfb5ab28e28162a7120ff8d99d462 (by decide +kernel)
private lemma c788 : S 1030511969 1031794969 := k 45 15972 0x9e8fa34abd5fd8ceb145e9795a765b3a4d09f64959b73b2284829f5fc1b28c9f7316e1a6ec21b52ba4045cf71b3bc967bd56f060c87c58 (by decide +kernel)
private lemma c789 : S 1031794969 1033079071 := k 33 16006 0xa955790a12cef06e14b0bf5f88fabffc6e2eac28cf091a1c23ac422f5519932a937470ebf9616e7ea20da8fbeaad84691fff3 (by decide +kernel)
private lemma c790 : S 1033079071 1034363699 := k 68 15946 0x7fbc218f66adffa006b52e981db714bccada8ff64ccab6be1b4594027dedcd4c9c7adc7b151f99871f9bbb138a1cd90a7b7147de317f7704f7e4371650 (by decide +kernel)
private lemma c791 : S 1034363699 1035649289 := k 57 15978 0x5888374df99d70ff00aa125db62fec4e3453847e4bf74bbcafffc78d45661272f000c916096026ed05583adcf396dda6042b26152c042a533c9f3 (by decide +kernel)
private lemma c792 : S 1035649289 1036935721 := k 36 16030 0x2aeec631122be051c905e11a6b3542aed0e8cd3743a124a6dfdf62d83282e16cfa945b7d9d595eb301330787cb2dd65f457d9281 (by decide +kernel)
private lemma c793 : S 1036935721 1038222667 := k 50 16012 0xb5498638d79195d73522b7f67a7729d5263b75864ef37b84d5f13d1a870b36c6de4dba8d98f654db174298843349ed470d6db28abe9d7502a (by decide +kernel)
private lemma c794 : S 1038222667 1039510453 := k 55 16008 0x55c1b358ba9b24146a5a9d932151346a70abe3dc7a3ce46f131302c897cce94e0d791eebfbc5a33d958088c0f9918ef33b0fa92d0227ec2966cd (by decide +kernel)
private lemma c795 : S 1039510453 1040799139 := k 71 15990 0xeddb1f464a17a2d82e4f4539f0752b4224e672729722757461d13c393f116d1bdadcd45e0ebd7857797d7c1c46f76d1cfcc12565b78b6fc16bf1fe34be9 (by decide +kernel)
private lemma c796 : S 1040799139 1042088477 := k 51 16040 0x2c901e32e066e9a47d94125dd45fe8ecf07227e15779d39e909538b0016e6c9352e08cb00149266b948fb42d54ec3d046ad5b9d9c8d41a8b21 (by decide +kernel)
private lemma c797 : S 1042088477 1043378683 := k 51 16050 0x2c6f584c215b0ae5f51c7d7213021446219aa96bda5baf44062d173744f9d3900248737f42e224c68f886d9721affd9018fa3559e76bd3ad49 (by decide +kernel)
private lemma c798 : S 1043378683 1044669487 := k 58 16044 0x18dc8db1eab0e1599fa48b20fa777af089e6f1b2c6e8ec7b6c9ef947212b8dbc7b3dca5f429be71dfd918391a4669dce9ad139c40ef1364d438c50 (by decide +kernel)
private lemma c799 : S 1044669487 1045961143 := k 39 16094 0x2e6c1873edeec32fde631be18e599d2e4b10d92a7b3533cb62e44b04a68c90ce8c7f70a2962e83969f977ca3194819afb7da1e87a (by decide +kernel)
private lemma c800 : S 1045961143 1047253793 := k 36 16110 0x1fc7e040ef91981992dcadd809646e3bbd3901a58e60765488d07007f3840f40c44f855ee4787c1762e2f13f7817af6c4f35c577 (by decide +kernel)
private lemma c801 : S 1047253793 1048547089 := k 50 16092 0x451a087f764c197fac431e7a5959c4688588a5b3d399f2cdf37bb128959b125c6627c289cee8f07c00e43561416af1f6e14a853cf6d88d0b5 (by decide +kernel)
private lemma c802 : S 1048547089 1049841503 := k 43 16116 0x279349776b24a3245c03efc875691a74aaec8fccaaf68752397365b06f266168c6e5ea5edd0024434c9e71e5d512c4c35f7f2760b319f (by decide +kernel)
private lemma c803 : S 1049841503 1051136089 := k 54 16104 0x12f756ffcc43eeacb64f0b23d601c331e17899dca2eb17ddbe318aa4d2e5771c557fbd8749f1bde77ef882a560bfec6015999befcab661e0d11a (by decide +kernel)
private lemma c804 : S 1051136089 1052431823 := k 39 16144 0x5a76091b7cd08f4f0bd51bcb6a729d2f5d0e0c6e5d845cfd86c4d52b42f2fd4397f6ea1a6bfa1961d83afc4f280c916c59b4c855ad (by decide +kernel)
private lemma c805 : S 1052431823 1053728551 := k 49 16134 0x1d86ba152979072f3c512170f0f125cfa8a9ce781c900ef1b47ab21f35916cb2a99eb432f8d2fa12cc39cb12fdbcaf18366df4a161c66422c (by decide +kernel)
private lemma c806 : S 1053728551 1055026111 := k 38 16166 0xdcd11fd84fdd182abdddde5aebabfdab16c9b3028cdbc089d719bd44d2f2164b9a6b7233fb7f9bb0d0921546d09087e835d294ec4 (by decide +kernel)
private lemma c807 : S 1055026111 1056324629 := k 37 16178 0x16ef0e1010119ccdb0050715eb1ace52bb938ba4b2d17bac5c18311ffe7e65e71fe7df63d5c30710c30473c70759d062e99a4961b (by decide +kernel)
private lemma c808 : S 1056324629 1057623871 := k 36 16190 0x2fe35c6b775613ab5b89013b169127f610e320427ef89401db63d99e731785496ec046c187b1021b7bd2ea5af247611246f3c0c9 (by decide +kernel)
private lemma c809 : S 1057623871 1058923597 := k 65 16142 0x2ec20dc457ee8bcd20328558af18f3906219ca930d016c3b4e25491a065b7458fbd7dbb5c9fd96f90dfd19d979266b55d62ca4328a120fb21fe02a9d7 (by decide +kernel)
private lemma c810 : S 1058923597 1060224317 := k 44 16194 0x14d8054e565d3939ede4e92a197cc8bbbea950ac088d41ec6bd9fb1aa7c71046ad1db24abc7b02cf53c8dd59e285d22dda0d251a9007ba (by decide +kernel)
private lemma c811 : S 1060224317 1061525701 := k 55 16182 0x4197f80b32e2eeb881d59f29b885f81435b974c6d0f2333cea5f9421c0ee2172a611f6f9f854d399331c4a07743e79c1ec817af386ac7d4f806c (by decide +kernel)
private lemma c812 : S 1061525701 1062827993 := k 40 16222 0x32dd27c94db48c46a8adc8c4f78e7cb21c6c2a810a33774ccd234d734e05c2ac1e95f07373946b4b7feff53ef09f704a23168ec4c17 (by decide +kernel)
private lemma c813 : S 1062827993 1064131231 := k 55 16200 0x5af804cfcbaf5a732f0afeed74bdfe481f00e2e9b028c3cad7116e4d30bf93accfbacd41b1f9cb4fc72b4f25d3faa73632d1e26d29653ccab635 (by decide +kernel)
private lemma c814 : S 1064131231 1065435229 := k 39 16244 0x717e686d22ea40d7e9506aa961cf59ca51964b424573eb2fb07880b179547f57b5dc2b3dc8dd0f0615d49e39e916fb0713d1d0e3f5 (by decide +kernel)
private lemma c815 : S 1065435229 1066739903 := k 37 16258 0x198688343324c33782881562fc0ba5ce387764faeea431b71b52465fa40734c4befc661ccd841b5467616c9a4de5a38f7686f77b9 (by decide +kernel)
private lemma c816 : S 1066739903 1068045529 := k 31 16280 0x140a2a1dccb40f0753aa7bf487e04b04adc1fb4a73f4c78336e12dbd65f353ad71c1f2d7d9dd8c88d98f9330fad4ac1a903b (by decide +kernel)
private lemma c817 : S 1068045529 1069351861 := k 38 16276 0x89fa2e9e5b7e5558b457ebc48a83a5b8eec362f98f1f8ce785ae2b38bf715ec39b8071b315a15b420e7219ea20819859347db60f2 (by decide +kernel)
private lemma c818 : S 1069351861 1070659103 := k 57 16248 0x48e266727034e13a3b1eac53e8e4499e0aaa64d33c6847f6fbb29590effe7260636caf03b1755781d9af7edb7fdd57864ab3dac24dfd6d8baee2d (by decide +kernel)
private lemma c819 : S 1070659103 1071966781 := k 45 16282 0x9f132e33f43c38435e677e75f6bf817f3a38fc232e5ea45102c321ffe6b18fa3999a5a95d6d1429b3c00fab9b16905939dde5756cd068f (by decide +kernel)
private lemma c820 : S 1071966781 1073275417 := k 58 16266 0x16502c1fe0b8835f1e2a730371e3e1f25da1be10739b466f27c496eb90bd8cf0475bd0809f28c8514770d3d6906e6de39f1c182f68ca3d213ecb16 (by decide +kernel)
private lemma c821 : S 1073275417 1073750017 := close_chunk 36 16314 29 0x2bb6ab47bdfeec7ccaa12b018042ea0fce6c35 (by decide +kernel)

-- =============================================================================
-- SECTION 4: BALANCED MERGE TREE AND STANDALONE QUADRATIC STRIP THEOREMS
-- =============================================================================

private lemma close_full_band : S 268435455 1073750017 :=
  mrg (mrg (m8 (m8 (m8 c1 c2 c3 c4 c5 c6 c7 c8) (m8 c9 c10 c11 c12 c13 c14 c15 c16) (m8 c17 c18 c19
    c20 c21 c22 c23 c24) (m8 c25 c26 c27 c28 c29 c30 c31 c32) (m8 c33 c34 c35 c36 c37 c38 c39 c40)
    (m8 c41 c42 c43 c44 c45 c46 c47 c48) (m8 c49 c50 c51 c52 c53 c54 c55 c56) (m8 c57 c58 c59 c60
    c61 c62 c63 c64)) (m8 (m8 c65 c66 c67 c68 c69 c70 c71 c72) (m8 c73 c74 c75 c76 c77 c78 c79 c80)
    (m8 c81 c82 c83 c84 c85 c86 c87 c88) (m8 c89 c90 c91 c92 c93 c94 c95 c96) (m8 c97 c98 c99 c100
    c101 c102 c103 c104) (m8 c105 c106 c107 c108 c109 c110 c111 c112) (m8 c113 c114 c115 c116 c117
    c118 c119 c120) (m8 c121 c122 c123 c124 c125 c126 c127 c128)) (m8 (m8 c129 c130 c131 c132 c133
    c134 c135 c136) (m8 c137 c138 c139 c140 c141 c142 c143 c144) (m8 c145 c146 c147 c148 c149 c150
    c151 c152) (m8 c153 c154 c155 c156 c157 c158 c159 c160) (m8 c161 c162 c163 c164 c165 c166 c167
    c168) (m8 c169 c170 c171 c172 c173 c174 c175 c176) (m8 c177 c178 c179 c180 c181 c182 c183 c184)
    (m8 c185 c186 c187 c188 c189 c190 c191 c192)) (m8 (m8 c193 c194 c195 c196 c197 c198 c199 c200)
    (m8 c201 c202 c203 c204 c205 c206 c207 c208) (m8 c209 c210 c211 c212 c213 c214 c215 c216) (m8
    c217 c218 c219 c220 c221 c222 c223 c224) (m8 c225 c226 c227 c228 c229 c230 c231 c232) (m8 c233
    c234 c235 c236 c237 c238 c239 c240) (m8 c241 c242 c243 c244 c245 c246 c247 c248) (m8 c249 c250
    c251 c252 c253 c254 c255 c256)) (m8 (m8 c257 c258 c259 c260 c261 c262 c263 c264) (m8 c265 c266
    c267 c268 c269 c270 c271 c272) (m8 c273 c274 c275 c276 c277 c278 c279 c280) (m8 c281 c282 c283
    c284 c285 c286 c287 c288) (m8 c289 c290 c291 c292 c293 c294 c295 c296) (m8 c297 c298 c299 c300
    c301 c302 c303 c304) (m8 c305 c306 c307 c308 c309 c310 c311 c312) (m8 c313 c314 c315 c316 c317
    c318 c319 c320)) (m8 (m8 c321 c322 c323 c324 c325 c326 c327 c328) (m8 c329 c330 c331 c332 c333
    c334 c335 c336) (m8 c337 c338 c339 c340 c341 c342 c343 c344) (m8 c345 c346 c347 c348 c349 c350
    c351 c352) (m8 c353 c354 c355 c356 c357 c358 c359 c360) (m8 c361 c362 c363 c364 c365 c366 c367
    c368) (m8 c369 c370 c371 c372 c373 c374 c375 c376) (m8 c377 c378 c379 c380 c381 c382 c383 c384))
    (m8 (m8 c385 c386 c387 c388 c389 c390 c391 c392) (m8 c393 c394 c395 c396 c397 c398 c399 c400)
    (m8 c401 c402 c403 c404 c405 c406 c407 c408) (m8 c409 c410 c411 c412 c413 c414 c415 c416) (m8
    c417 c418 c419 c420 c421 c422 c423 c424) (m8 c425 c426 c427 c428 c429 c430 c431 c432) (m8 c433
    c434 c435 c436 c437 c438 c439 c440) (m8 c441 c442 c443 c444 c445 c446 c447 c448)) (m8 (m8 c449
    c450 c451 c452 c453 c454 c455 c456) (m8 c457 c458 c459 c460 c461 c462 c463 c464) (m8 c465 c466
    c467 c468 c469 c470 c471 c472) (m8 c473 c474 c475 c476 c477 c478 c479 c480) (m8 c481 c482 c483
    c484 c485 c486 c487 c488) (m8 c489 c490 c491 c492 c493 c494 c495 c496) (m8 c497 c498 c499 c500
    c501 c502 c503 c504) (m8 c505 c506 c507 c508 c509 c510 c511 c512))) (mrg (m8 (m8 c513 c514 c515
    c516 c517 c518 c519 c520) (m8 c521 c522 c523 c524 c525 c526 c527 c528) (m8 c529 c530 c531 c532
    c533 c534 c535 c536) (m8 c537 c538 c539 c540 c541 c542 c543 c544) (m8 c545 c546 c547 c548 c549
    c550 c551 c552) (m8 c553 c554 c555 c556 c557 c558 c559 c560) (m8 c561 c562 c563 c564 c565 c566
    c567 c568) (m8 c569 c570 c571 c572 c573 c574 c575 c576)) (m8 (m8 c577 c578 c579 c580 c581 c582
    c583 c584) (m8 c585 c586 c587 c588 c589 c590 c591 c592) (m8 c593 c594 c595 c596 c597 c598 c599
    c600) (m8 c601 c602 c603 c604 c605 c606 c607 c608) (m8 c609 c610 c611 c612 c613 c614 c615 c616)
    (m8 c617 c618 c619 c620 c621 c622 c623 c624) (m8 c625 c626 c627 c628 c629 c630 c631 c632) (m8
    c633 c634 c635 c636 c637 c638 c639 c640)))) (mrg (mrg (m8 (m8 c641 c642 c643 c644 c645 c646 c647
    c648) (m8 c649 c650 c651 c652 c653 c654 c655 c656) (m8 c657 c658 c659 c660 c661 c662 c663 c664)
    (m8 c665 c666 c667 c668 c669 c670 c671 c672) (m8 c673 c674 c675 c676 c677 c678 c679 c680) (m8
    c681 c682 c683 c684 c685 c686 c687 c688) (m8 c689 c690 c691 c692 c693 c694 c695 c696) (m8 c697
    c698 c699 c700 c701 c702 c703 c704)) (m8 (m8 c705 c706 c707 c708 c709 c710 c711 c712) (m8 c713
    c714 c715 c716 c717 c718 c719 c720) (m8 c721 c722 c723 c724 c725 c726 c727 c728) (m8 c729 c730
    c731 c732 c733 c734 c735 c736) (m8 c737 c738 c739 c740 c741 c742 c743 c744) (m8 c745 c746 c747
    c748 c749 c750 c751 c752) (m8 c753 c754 c755 c756 c757 c758 c759 c760) (m8 c761 c762 c763 c764
    c765 c766 c767 c768))) (mrg (m8 (m8 c769 c770 c771 c772 c773 c774 c775 c776) (m8 c777 c778 c779
    c780 c781 c782 c783 c784) (m8 c785 c786 c787 c788 c789 c790 c791 c792) (m8 c793 c794 c795 c796
    c797 c798 c799 c800) (m8 c801 c802 c803 c804 c805 c806 c807 c808) (m8 c809 c810 c811 c812 c813
    c814 c815 c816) (mrg c817 c818) (mrg c819 c820)) c821))

/-- Pure-kernel prime-witness extension closing the entire `[268435456, 1073741824]` (`[2^28, 2^30]`)
    band in the quadratic strip `m ≤ 4 * k ^ 2`. -/
private theorem erdos677_close_quadratic_strip_268435456_to_1073741824 {k m n : ℕ}
    (hnm : n + k ≤ m) (hlo : 268435456 ≤ m) (hstrip : m ≤ min (4 * k ^ 2) 1073741824) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  have hm4k2 : m ≤ 4 * k ^ 2 := le_trans hstrip (min_le_left _ _)
  have hm_hi : m ≤ 1073741824 := le_trans hstrip (min_le_right _ _)
  exact close_full_band (by omega) (by omega) hm4k2 hnm

/-- Direct corollary for `k ≤ 16384`: closes the high-m band `268435456 ≤ m ≤ 4 * k ^ 2`
    of the quadratic strip. -/
private theorem erdos677_close_quadratic_strip_2pow28_to_2pow30_k_le_16384 {k m n : ℕ}
    (hk_hi : k ≤ 16384) (hnm : n + k ≤ m) (hlo : 268435456 ≤ m) (hm4k2 : m ≤ 4 * k ^ 2) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  have hm_cap : m ≤ 1073741824 := by nlinarith
  exact erdos677_close_quadratic_strip_268435456_to_1073741824 hnm hlo (le_min hm4k2 hm_cap)

/-- Modular bridge: given closure of `324 * k ≤ m ≤ min (4 * k ^ 2) 268435456`
    (e.g., `erdos677_close_quadratic_strip_up_to_268435456`), closes the ENTIRE
    quadratic strip `324 * k ≤ m ≤ 4 * k ^ 2` for ALL `81 ≤ k ≤ 16384`. -/
private theorem erdos677_close_full_quadratic_strip_k_le_16384_of_below_2pow28
    (hbelow : ∀ {k m n : ℕ}, 29 ≤ k → n + k ≤ m → 324 * k ≤ m →
      m ≤ min (4 * k ^ 2) 268435456 →
      Finset.lcmInterval m k ≠ Finset.lcmInterval n k)
    {k m n : ℕ} (hk_lo : 81 ≤ k) (hk_hi : k ≤ 16384) (hnm : n + k ≤ m)
    (hm324 : 324 * k ≤ m) (hm4k2 : m ≤ 4 * k ^ 2) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  by_cases hle : m ≤ 268435456
  · exact hbelow (by omega) hnm hm324 (le_min hm4k2 hle)
  · exact erdos677_close_quadratic_strip_2pow28_to_2pow30_k_le_16384
      hk_hi hnm (by omega) hm4k2

end Erdos677HighMFiniteBand2pow28To2pow30

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2_H1_R1.H2 := by
  intro k m n _hk hmn hlo hstrip
  exact Erdos677HighMFiniteBand2pow28To2pow30.erdos677_close_quadratic_strip_268435456_to_1073741824
    hmn hlo hstrip
