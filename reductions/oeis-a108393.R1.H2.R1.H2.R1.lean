import OMAReductions.R_oeis_a108393_R1_H2_R1

-- Credit: @para1lel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/30cb6cf7394e05c361e2359134eb48e4cdd853d8/proofs/oeis-a108393.R1.H2.R1.H1.lean (GCD witness and divisor interval checkers)

namespace OMA.R_oeis_a108393_R1_H2_R1_H2_R1

private def trialMultiple : ℕ := 0x7d2d709d93c7ce10bd94ce1a1880593109b980165d24cfde764938a5f4a0de6cc66078461469feb2fe42d79409fe0cd62748374341cfef6d8e774dce6671fcc6eeb10490d3c3afa04621c3d664be50daf258da27ee5b3ee38e459276d3d0b9418722175854359aadc4eb7f6e8f45a4c7033b69dce1ad985eaf7fd3b7bfe5a05dcc7b81b676e625411df074958f5374ba677d80f14b5d985c80334ff02c24df715b2659ddedf8e0c44d44e0f3344016ef291d34b93a435431d08e48a00c6150bed814768119962a8c746ef8b5f4cfaff7da36ac222821460e93920a63e19281a53cbbf3426709cf51f9993fa412c89bd1bc17b28ea70632b65ea219ac60d9f9a96e5bc6c91630d08cb1ffe7d951cd5127634b333bd28c140a8056d4071c2a05c06bba1acd078d1c2846c62ec7ec0eff94c39b406b9d834d59d7eaab9c314263ba8becb1cc45fc353209273dfa371ddd8b1e7d227243a784e983bb2b24939d5ea515662efde5d7b6b2aacf3d90fc5611b1e545d60264685314e74f012843e08a4c9639b9a10a0fc4ca3f4c5043e44cf7385eec1455ff5c56a1e0d699050fa792ad428cf041b2c44d778fb0fe205e863e01e502f742c766264539925fe9f75c46b0f36cf0de185e87ff1c4bc253d9bd46401cddc7352f5571cac751d60c6ca55b3a1430f73546b3f5a71806bfc66c9f0613ccc9c0bda8feb2989ce7de98507916ba24083a26da8ef0360542a1d5b71e99742bf30041ad214479ba16da567d628f920e1c25a79f70d7e98f2c1bfe5d243f987cc7885c0f05c5d01c884b23e7855097b612207667727c19a7985af137475b5d057bb41041672997a78a15f98026890e6da5c6f0f2ffa0ad07e735eb197463e5b413014abd3307f8fa38a1c413c27019544443b239007eecbd733621bd62edd8ac097bea831eff6df9953f5b15bc1acf8beb136b9ffd48d6863a47550f4148f9b856390ac38d91360fd549e8176948e7c46b1b9e0b35e3032f15e2b57469e619da471a00ec10278db8d643241c7fc50064bf1e23f923547036b2caabb7727d25bc4483f7e284af68b3a10865b0fdfe4c278a949c3ae43e061ae5485128dfb3bc86b7f5228b2687234c5ae8c3c2437e7251ae4b412f1c22c4973bf9f5ef66c96aedfca6cf5cccb24224f3192abe01ce9959d78cd3e4bba55ac3523d3b73fa0e2ce84e5df7582a4ef18ab33f60214cb5e7cf0d5f08aa5d9b2810820ed9da8cc85128a7d1db3a300663c10139cc6740677059703d3e4ffe78d8096e561e889c4880e5166d8aca87fdb7f75edd811deacb3aec81c8e8f849c3678095c7f1373b8a6205890145bd4c48b99ed89876055f6cb7873287c73cc0bf19a17d68f99d5254afcaaa98eeab98336eb19ae16a7d80979811c2f3859925f336ac4da3053574aa414812756c89e541ebe4ef7b46ca212f9cb84e58d6c8f5c728eaa6d3c387a3e7aabe3e62bfc42304e4d7c286b2cf639f7c57afce9320c3782c11a2ed42b407f6ed8c40c78354e3b517ff37eece3859a62c62e1d43b81252c23863a98104e876ab76eb26ad3e56ac754df338690f37b31da87dcd91bf7c49a59fb69adfec5c3170610a9568c8a565b18a74a6f02940a81132e5d5d0aa00fb0b87cab1e0ed27ba315d9761dd55e06ba0f7a41115c23c2cf52d9c46dd043e342ce2242a4bae2c82c4256f4fd1c0f5942abe945484d27064929d0f5b894be51cf2a3b7de97658b31489fc9cb76bd33d2e79c38a866ab90a2ed3ed34f7c0f5d9dc7f7e1baa226e8388457045d1ed0f7dea19d85ccea1710e80cbcc22e2420915a4758ce8231450adc9ce145e026ecc4a9d4e03cf845f803cef7bf3d229d3608d6e27b2b9001169532acc647491e4b438165dd08b5ed6a604319f15302467c00ea4963d91259de5b5031ff0ff2e03814f43adae0fbe4aa8e809d3a1ca3e7e888eb02ef12d6c485e1712018657bca71d379ccfedd1755964c437ec09682537e33f4092ee2d3ecfbf5038e57a56d5188287b5e3ef1efb950072560e83206ee20844dcc7ed18f2506f844c02cf2452d3a975b5a8882901a587f5dcaf813e6b2f5501d4eb25b122c24832a8a3ed7442e72605ab0dc0cacd6f45ebf8e7bd03c7b7263bcdcecba7ed847accff3fc1bb8a7b676b886f77d26029bcbd95b21664ec523b46cd7f061ff43ceace98126666b1a9fb1fd21750509cbe63d913b18001270a081ed186fa35a2fd13df14314a94219dd33bc855b6777e61f7e34da0991f4f3b2940c4709beb3c845ccc46c0f1edae7109b7e9d0a3e64f5f2c161300695dad3b68118ea8ad7e59eb6748a33a94540620d5b86f83aff2fdf2d94ed57ecfcb79b895e70d3994585f3b56d41a31d7429b8502628040e9d217b7d10474839e2287a6f4daf23a80e86a90d78cd84435c758e079e7a829f4ac5c098284e2a7fccbb7d813a965740cefd3df17a683bce1592bcba98660c77520ce9e4f144a032e6ddca6632c83a9559cc5c2284b44a2ebf583f9b7f4c789b171a5d5395f58614ec8b83cfdf06655e5d29f9f1f628eb12817c722ea2044162a5672990788ee468d93d13d5cd8aa7f50961c57631f6f5d52ef316ad22ae1c079dc873f78b81368c0878f6bc720900e82ca2cd9dc9a078e7e67a328e1991a4c70f9a3b606cfaa9f6b0f19c832a2892585601dd4f58510f3a83016e97c4d2a06d05569451cad4d103b1028ab6ba776821f09b038093bbf707e9ba4eda1107a47c511ca41d8ed749914d4e68c79d849cb37ac584a9fc011231cd4a6be004526205747e44e6c655a612d17c6439f75a421275f488241bc39fab23a86ef53c0c0ccefa30afbf73c62354f341c0cf4ab4c82ca7be875ed0b73d7ae4dce0e16350a3cff112a7669220a0bb1e588ed40f85afb9770fe7601b967144ea6b48492692791e951824ad7cd9c7536b9064e0e06e8666eb4016e7c74882f71ba8c81591c13480cae084f3e67ecd2bdb9e49bfbf0ab9eccfb2172b216a3d8245440fd1b9a310bd589c6484e82603cbc3320e769c4c9553ce57ba1454b36b27b5c8377f6144bafe3200db16e00ba2410ccee790bddab0ee9a2c2a4c53f05b519cd19944b17f7055c37f05a632ddffb74c0be99b44999ac633f2e108ca40dbcf47dd36f98a59554024d88acede1c63cd4b98af6fa1ce42f7365d3ffeffea149c150df5189ee959438fda8474e450896ce57dfe6bdb451cf55eebc5fd17e42aaba5d4699bdf633d8f2105243392f365034d84f3facb44acd618b65b3e3f0b9ae463c6557c079ae1f73d786f55f50d3ce0913b27bf0a055d3c0493ce32eacffba12562ab2f64abef87ba7f1bed265ca281e553e64762566a278831742458a7b6e0e304a94179d9d0f3a667c62a6836c672b31d570c879aaa141855ba40347edd9af90938fa62d1747a1e19fc7388ab4a5b56b8c7af71aff417c8f789838b5a2f89878f09d2bb7ae9f7335560cbcd03a4af50db67c04ed20e5ad593105b9f3bf29754c34f24ee70f385b46eba716bda595c2bec5bea245d9f7829d92ac531e911e18321685b24d233d8aeef2eb6c1eff5f442c609b3f677a11dda03393e4f35820b4a6bba7a421179693c3c605d33612504c2d685508f836b630fc14e54fc1ba3d2bbf0c3798e4111437633fe2d01417e15d0b7a476cf46213425782fba2a23697691d33ae54ff42410d8a2533a09140a57ab249eec74c2446c36d4cc06d4ac6a44585cab5f28dee613f60469a7703d0a3256974473b53ac3360cc24ff9b79a0483b4f3653667e5f517986027e0c33fe653a40406c3b5e71d307f8169aae2883ad67c10476dee9abf5722852b6fab93352a83c592f90d5d21f09b4a4a4058cb3f1b3d22e1c8a06f7af2cb00cc634e32fb293b0c15559659a58f5421d5ca4277f4cbb897112c4b8803583bca4107321c962fa00cf234f43e3151f1e4b7b82bb5adc4a035dcc7b21b2faa1dfeac76ccdd84439a2b087073f0337ed4bad1f8a157d2056c2479102f9a52cbea222d1a497a048b033a7aa3a6b28f17aec3368ab4bfa620994acda4799f33dbb0e34896f8e8af4c473dab7d0011f166b97177465848170706972c75b8001666a7ce65a4554833672840fa090c314398319430ef2318c838ece0c9bef977481393065a2a9a6b876b04c4577ffe149c1a9e6440ac2a778721124a33c489c823e8f2c8f8b2243870b3a410e3203f5b2f0133a242e20fcea0544dec5ca8f2448160eeaf6d027986191dab52ade502d5a40442311030855fd4042fc7cb48d852c8618a4d4882a3d2aa09b038a4264df0247d9b3895f92cc62e836dac55d539a9bc13fb0e9715c8d5251bd521f7980b32e719f531e1560f8f9d7417da48e1c2c55c1134ca4793814fe881d1bc64beaf3867718fbe55d67a7b30897691be2c67600d7b946b475c583263992890c705015bf603607d32ea9e465c356eb1f907fece015321fa40323844c789100db897bb487fcc3ee4be06aabcb162717fbbb996b86d543ebdd43efc3dd344714fad1b4af3877affd2f1244d7c053597a5a8b89ec90bde1b320dfb8aa83f29b17e9aab00d729bda9ed1f691e298a8ca855ddf7e9e27b955b0ef9396b43b37f49bff081264985346f45146a280901172f4266c6b53a7bc0775b8c42ae2b02aa9d9719e52e618808eae26d76f09f9c166958707446392ba54c67d488bd07d286903fde8ba86cc5913c1755a64abe287e672580b4348cac185c78508083d198d08148ec02c7ad50e3f3f36d6d1c6a00ec7dd67a5b28f09247750517374d367041609ea54a9215bf997686aae8375da88a315a9495c79b3162129458c87bf4d39282f3e51de9c64c06b02300c157b45ce7020cc13397c8a7a1e3b1a1f23ea3fbfef9bac19025c6d331e66322050f35f108519a563c54b9947069254c32c9bceb4d1ed3c1ea82e7328f591b6618665cba836632687c760fc92c4e70d4d47e3a8c3386d20a90fb825cc5f7420d7a461ef3edc8198b1c58e65996b68eea7ccff86aee40b6e8881475ba0a3ddf3e2e036bd195f770a3527f6a3be04368967ebcd739d5d27b0a3630e7f8353968fadc0f776cc275f767645c94d3c370079a5dda1177bb693612c54cb2b9f9f04af46fe16c9053f448f72a28d4e71749950799a03afeb7be4a3915f7ce39b1f82dde0efeececc4d574fc2071e75d19b54c0be81d57cb22509a539b495aa0026594b311a366b7e646300ecb0cf1a1684bc018978a80be385c1b1672a2c1b451e2df9187418072a9df0eb94f1ba40c5684a58a0ad65f13de3e49c80c9856a3304a3a86db693a6a11696e8cf069c266ca76f2c22363d4eb02ad99a902c77f8f7a381658d9ec5c7a74f40186b71ad92609fddc65cfc40b44460b8c3b932266829364fe2179e22be090b4f816a9b0c98a3ec8917dcb700201145e805d7cfffdb3abff0612f8ba040b8ce71e3ab6a44df24983da6293c821dd1df59cfd077a2760e7bed7ec95ff3e3c4dadd3b6b1a25ccde48416803bf7f165ec037f96be24ba1f380725e942167c9311bd5caf1af6cab908058ff6ec6e40af63730c53b8680c7e09f2a347507667cdd5e1c882c963d554d745c7c0ac6fe5cba31e3f7ed16a822c44be148532fd38b16a68958814444bab9707de67a35ac8bde4d25d8f89d8efe7a30888b28b2be783605975a02dd991ad738210f56d09d951004a485f8d029ad24897aec89580ab8cf2a52090387ccaa3992df1f970df2fb1f637da43ef6b2bb07f05e3838514e6f025a1118238277036d282392293c3e6e4f1ffc3203436caa6c5a78962011889f78f2b49a69d332faee67914796989109e519b95e10be4becd7d01796a41904c73b409357c33f3618d5cf3e05a06e5b3b82f2d78cc9f47b60a797efc26da124062007f78f078eae1c91395e867b2f8fd2791a5b79105fe78d52e1fb29ab53f398dcc316b38800cff8af85010754d8a403a033ea480b91b03bc8f1c9b450b985feb7ceaca401e8161d08ddb5e9f6c7189a84b706ee86b26df5c1144f6334b7dd979ddc474f8cbe1229f9477bd1b96918b3a80324f33d8f4cf0932e74215adbc02feb056fbb5d8f39ff2bfb9cb910c04159c08ecbc2dfeb4acb7665f01f3e088f1000a2ceea9f369750b66fa08d446f1e72a7aa3a19ca90322151f0352fca17ef5e36258bcbab077c92ca051b09f413c59d94379e7c6be2cc9e5d1edfc6afbdfa06a9b95ea94f819919d7e59d2bed2098c89380bdda04c84f5bd3b1151029914d53f71d53fcdb934775e165dccaa2fe1c5ec76cbf04cf9060713424dae5898d6f48b22cb6214fc76aba06c06e8e5a01f1801acfea641261d9f8d3e57e8c1a5af48d7bd59cc5e2d50aad189e2df5ef62272505c5fbafc0d750df897949bfaf7fd5c20e3ec29f3c859e6881340cc5950789816cdfe6027f6457b8ccc911c83c112dfe54be3fc2a439456a57cbe38e4ea9ac43ee13d41c565a8b80c2b296a2d0f89724c1cfdbde6c44aecd4ffed14f207b73789c4d028b6db73f378fe0c178d7707dafde1bf30ee5cd87ff0cce1472586002e31924fb3c186bccf174b0868de01006dca24a2a75040feecdd4d6c14064869a225cd700ee61387e1a501bc2563c01c0b5dd7cdd914a38d254a2e4dfddfc7ea6113cd212ef1f181ef0b3a3f8359a210b66c5093806e4cc5005455332b3009c9d04e9eba64e3ddafc630ddf99aecd8ff1dcef2cd5206f651c4d9eda89bff90e35e6b6754f980134b37a9385eeffe23141b98378d5faa8d1fbe748a04eb7f22034288317e7762e3c8203fb114141c436f3e34b1f28559b3a64165335262234d8f6eb6d77022f3d4b6f8d2263491cd0e57926a5834a7fd2e1d0291d8bdf8ef9b7b207364e01dbab5d1f059a164bda271febcb9f60b14effdc8dd4bf38b3e331582084c99437090e57626fdb8ced8e3683e5e55f8941b19b7cdc63478c5a36954c1822b14c05276cc5da2d846b8d470cd27f4ae92a9c8516866e0bcd64bfd98af731e120ebdab5587cb1fc152d12dd635e008101636229352bb499d918323687326f0fd53ed50460b4c7e05580573e0af7adde1bcd6bb70300d2037d75c463457487039149f198975d8a22b32872ddeaf6bd87371e1205f0cdfad38eb8178f831039e7a02a001585eee0a2daa4222df5456c7c99ecd672cefd4f10277208f4e174d721149c0d4c8ae7538a2182b759aa1f622a4d069ada78e9ebad5e716178a621660fad4d52418b73256f6d52d1608560feadf97728f7a284e199597ad9dd32ace3e7f9e17a2a8b665f2dcd28ca690c55225c6076611e9a69252cb89eebb832a28f04254f25245f05a49b2fd8ee356c237293320dacdc31c5ba67face06b1c4188d8ee611c7ab43bc528f389501f5a414f45030608d5bd36ebc9393a78cfc4aa9b2606845ad68d47df62d5cf560fa9959b7d4b55d11e8cd4e63ff47c171e856ce333e2019ee9cc010171659547a81de88079d4aee863724fdcc55baf50f308d7e16857545c879f93f0c87f18c8388a7516ef9a7b3af93e997ae65f42e0de12a4ca51db9be8ea82e4bafb486709d9fe55f6fdc6d1a0d1136aadfd44edb61ebd2b530d0c3fa13ef6e211a4a5f4fb9a210e0d5912a80521fe7e4e0ca3ea1d91a5fc71111d8463bb772dad3f26297e030714914ffcf73674cde5e0611a229dac12b2ae621aa8be49262d3f1697c78b7404a021bb7eab9c00880622db86da429429f9747290cf29db788174bb48b304be63bf2d895d5e18275c2fce0e3a5abaa85ab6ca5258ac5acd8c66077c1d9edba1cf1a5d0c4228c4c88165f6c7f8504a9f2cfc3e3d631692252273bc35986e78c3bb5390f45d52112d994f76692444cca7263c79d1274979866e48280015e55ea7c01cd3d20ce479c91536d1506bf3c29897b2021bc230fdb8ab128daee988dda22267416b78324f84346760fd3cbf12ea35d98ef4323d57c03781640d3db6b86733e1cfeaaf1c75cef86c3e50e4c379bdb56aa027eb5398c61131d70022e5b3f63b50f573f6cc99b6ca48e18267ac7aefcba32973e566e528901afceeb25cb2b0e3f5cefc79f554b2bd751ae7d95e49d1ea2abeee0527a9547cd669e981e2a819999249ae7bf30271b94653a1386b56671dbfe90e2de401aede50b6316834c1ad1799049ba0a7abd0a8baba167c2a0817ccde5f4593c9b20a3a2375b4d783d825cb34ac7819488975eaac2642478ae3f2fde84a77d8e34ceb11d2eaf0a6cd83bd94e1694c41bf5b95f4b951543c87461adfd93ba4020823c89a5b097da6c14a8f52f82b14ffa220b89e306e8f0d4517d0ff33bf3f5642fff9054f94196870b2a464c8f239a955c6a6ff20def28c344cfd98d7a25b3c81515af032c752f20bddb25b7dbc1747c10333ca9f8b651a17f0571de5e12c50dd64400d8ef2851e4b88f6170047d152dd94c40a6c0feaa8007efe1a4a6cc85bfe548643264df156c693562308352d652cc22b2ff44572900952f3b487aa7d71be1b3eecfc19826950be5f48332158e545f4d9a05aaa5b9b38ede45328d282276c8d8e0310fc712d22ae8412dd88709b7efa5aeae9ba9cfe733caa38bc8aab75ab5e61a18665688b594394e5626e491e4b18e6a35d7eeffc85c468847122cdb363f9614988dabbac96672abda7eb912076a6ff9b1f5af1d191cb79e8e95170c44f83438a859c15a69761859a5d2190c7c56f26d65cbf1eba50a6222edc9fd605c0e32d96e764c3591a3242808710411cf37307fd51231efdef1500dbd67cc7d4707e3c6b9edbceb97b05fa535bd7bcada94a59ae5b0d2aed07452708e53983cbe4e4814ca06fd2541dea73d4ba1e323c6f8531bce6b909f37065daef323fe7b9529047607db12b409ba7afcbf9284805117a9f2653969b8d11c8a49a2c0498965e4d22e5bdb22d261b883af250534912cd3fbab0a16a07aa74cb43ddd11c63462a78c1ad0b3b765cdd6369a00dfc03b441149c3d7d49c8f0dda453d3954d95f6d5a42b3bbd520b250a4bcc90f49308680b7ecc8248a4d024e7ae85db63d2345c93ef43332fca475eb5755dd76a436786363e2e27e92c2231ac2adf7b0fa72581a1e22df65da2ea19eff672ef0545c685274129743aefa22b73f62d9861da46c7bc8107068bfe5b913cb37d08bbe45b83fbdb498ba909b91bcf4ca3d435b56ba6e3da25deac0d6b704bde75fc6d2cc0a1ccb2173500f780e2ab984fea0b2714628ce571eb8c2deee818b4cfd3f61fda99aa233ac9ffbf6989c7450e8001fdc4d919ce214c85ea2496b61baf25f90470fe60b89212c8c79771b88fd4e6830c82474e8d2c5ef81b20337b46d0b005d703866e303d45613cf4a1728531f9d7b573c833d295e4ab4998168c05a79aaacf50127b476609fe5e19b37d20e585717dce5247ace82eb60580f98115ceaa58701f9ae48a7bf9670ac3e12155ef842dd25823645c9dba1e7a7b07f005f7fd811cd21598a7a0cec8b7deb62d805e8dd483875e806851f0c5e3fe579d1cf45cc0c5ac8df27420f31343a17b139abef9a47e992e4875c7aa34939b2e3b95cf06b27938574796511d5b25db9c8fdd2a65148d8eb093e1a146ca2999b55d9aee1148065ccc4b468324bf3a7e3f9317a71b14533049ef44c26e92f41768e3cdb422af680340d9d3254e3df4b5687342ea1a8e516d5faa438c8287a024f0405aa660f4505985421077f4ee19c2a780809c7ddfee73dbed1a467c7db5e756a7dccc4706727da2d00c69b64f1cc6099b14af9736a788d2dfd3b9f0722223e7f7f875acbc6b2a21c252640dab9c3a90223551e2f0b8d6f73d7a86b5207d1db475f6d59b5c6988108e6be86952302423319699951d0961f7e79fbc9cbfc707b724abf475b9970418721dcbc4f29aced33400d77c1434ade37c60327fdb71f06a26e26c49cacbdedbe9ee929757816e073042f982e8ad6495af15fc11578e50d715bf51f93a4a6a45107fe1967f31a126ce8d5648e2e57c7fcb195932ceef127d8f2e97a82d9cb62339d4c9229289ee79c0a6d425b318a4a85976bf715b69595b86acd3efd48a971017f37cb5af6102075ae9f3a7fd08637b7da1a3321ea95b64b4b91a8005e48fe646ae1e8a97e24859deb482130ba7bf10da8e45f3b9aba6563781aac7b11d3d537f360a73929d7b8b3b04512d5d73121ecfc0eed347aff769ff05bb724799a00b55b5bb36bf7c41b5ec8799a1a0e836a28361b3a46f7068d4457df6a33a7daa70270baed65b2fb491e863492aac3f77f78c24b7461d520ec1cbde1dfd3d1e1ec55f8b1426dcac21ddf2cbc44896b48676ee3ce0b27b03d35aa686490dddbedcb343f984db3090ccca1bbda052d7bd096cb9f7b22bcf723d3c2096ad5180fb01fce753a2fd26375edae806b2dbc8f33b682d0e535f2bc605ccaab5192f8b666284f0b66808f667c4b7f160b2bc42b5499657bdedbe9c7808ccf6a66256c6c66c1479d5763627a8cf1839020e8b09702668927315f5f9b1326dd0896044c2360a434375610394ff2b2ad6e0e9a25f7d3a3abbe93466094d88c8637c67f9e0c61e9477a458fec2bb73a63cb9d78b58a7c45ebff29c8a534e32334ad1a8909659251e9c701a20a02f7dfaaa569c9b29835b49359133907dd4bb50333d9de227015f3c3603477988b29547ad527431a5a376484e293c76353b5aca1457ede3650719bc0d51c9d1be7a903e8f7f70da075db42fefdf338e5876deadcdde176e2ab9633c629e30d115905d8a40e475b8b17cdb1635b4191cb11a33958acf05969de065d771b933985fee9984c6edffcb6a2ed89de5cc99445eaeddcb247cb4733e0f14e2c1de1e48b09f2d48e545c52e0401aba94aed560e25dfc3ebe51ea7d887039f9b7d9ccca9a9ce1d3cc467a95e365fd3a332730757dfd03ebcfd2823ed0de784488fdda4b0175dcbdd782bfd19667f10028310e38c988e47be2551abfdea02b37017f4a5a1818887e31101a8ee24983062c5173d89b3f5c9aae9ac941b4f41ed312f289c3a9141a3eeb044732c3c1a023968c51eb783dbe1205630c7047bf5b3549a9ba717da935237b59417ca3a0c111bfc6fdc39cef23f7ea798c4fd78622ad743b31ed7e4ab22dbdd74b190e8a64ced981174afb52bdd0f36a942785a9bfbee5125bf6ca121357c1ef084d0439553e707150a8c8eb59b28fd06b36acd4364704e4c3dba74d4e4bced15ba8d18fb480b97e92c910a4ff3f8623bb93aa708064e0877353f751372968051a722565b79724e7be232a164de9d989b00bb23af41d02b80b01bd83d3cef874aa0ac6ca5e4da20004975f98f3ce034a36e8061dc9670849ef0052a937e47edebdebc337a1f3ed941240fac702cf3fdfddec0b6a7d04b2b22342a6640a5f55070655beb502cc315a5dd5aa57fa67252ebb4edfb971ba45fc97f29ff85857bcc634751bb74dcacb5cd2aa484af96ecd88e13c5accd0273b8473c527e68975f0e9618a1cd313275cae9710f7753f6855979a56d8a6f07ef3c06cb81cc3a5deb19b61e9fdc129e711372f4a47e67e2cd1f947975522696cb19899756568db4e01047785d0e2b2a0bc4a73e3be5987bef66610545b95ec0cedddf5df505c1ee417eb9735cc15f607a499bb906f096babd65af6750f779417cd8c28ed893ee970590c0d2980ffa9a7f5971a0373d55127e0be9e66c3a3fee58b364baa812081455756b3c2953afa0dacae0bab352a49c7cf16571175f75adacc650c7801b2cf825b586b8a81fbbe613134311d44f87c8ba67f24fbaf5a2ad4b569c68de59f3eda50b6e27e310b78c13688fdb7b373cae9237f980625d7e24e0840831085f3a98cf826ee02059336fd47bf714811432136eeae414a87626b010d41fc1bc20773fb43ce291102cccf90e29f2375a5661d43c60ecad0be8255990ae8db04270217acdbf227f1102856c9dd5a23ea063fdba94c9810c6d4fdf1d5d3424ebc426287702e33e661e0bb7bf30fe4ddbb72fddffde84fb63e9978e8cf5d6b1dc38b0ae349b8244ad51a06728e2a1cf2e178ea9dbde565851278c7757b2c18e8be9bc67917290006d490c6027438a9c2fbe776065e2cd1a7260b113b672de3b68909cb092a435353871b39d6727c1db59b51fd7dcd5038dca7cff06d3821a66fc4eac5e0cb507549531000ed9b9d685e90a111a54d9c7ea887ee9f65329e36873622c726e9901eb24c86681ca5044dfe59c417da989745d004294524b20fdcf178d0c2e75a2a88e97661098f733e5bd2f942c7c3d768c3fe388e547443eb81768eb3e37c503affd5fdf674edd081cc48b6be9ec6a29e739f330825375409e71408872ba9b388ce644f0e5e72f2f4593844f13c41d0bf19cdc96d57254674d8a354f2dc5924119fea5cf79f7b973868ce6c70b7048d68129b8d972f721513a54310d57ae8eda8d3a06684ac81c62ce8374effe5f2a135aa2b53d6ecf4c64647a1dfaf9df59977a264391efe282aa95588364042f28f1fa471b3628497c45265e568906d5bac22aa3776c72b86f1590c8bae10d66ff140a3b5c0e1a19888877200e1b4f06205b3b2b951958ee4cd9c1cc79d7663b35eca140371ed0af31ccc8dd2063a44223a3ecf2e4fb248f9b87f09ce9d78d3fcb92bc8c7ecc68bd05e6d539f1245b3560de5ca560a29e5fcbd97097a8a23915f25f036ee8a196e0c7d8e37b3262384e85df6a46c5df8aedd2869935c9198e7e810be5fb1cb963204f981b85581f84599df1db098f9a20a3170b389b0d75361aaddbd312f7d985c5168cff4df34bf114f745b2030336e4cec940157668a9ed6bb38ce2ad5974ca5b8e65c715410dcc6dd6c7196c8bb4bad509e2c97e26a47908b3c732b227b9a374993e6cee652a20c420a273f9259ad000ba870ed5f7af8bc378d8bdabc5649f55c91d047e0b19b9ce1795599fad9ba73d0fb5a8229ea639e177046f94b88f5c4c63660deacd1a343e13ec43d1b7297d561e1afb1211b0c89f8e6458a0b024c9df9c389f044f24bbd50cda91298517be00515108ca45a00cd02591867288119ff70d05297dee1add9b1889f91a40e4482151487028e93e5c615c2b914a240fecabd67181bbb9d849231d07d6f1dc06eaa9f62190fc49afac59b29068e315c413557fdd91f8ccb07b8f4f83f3519ad61422c8f71124bec745e2d957922efd1919739286e386580f8ee68cf576c322744de38f243d8df4cbcafde955919193ab8f04f8e10d8bed8f7005c34c9a8becf42205d6ea8982c96c94ddd70ebc0203f11866fd991f204cc1235ca9d311cfdf208ffd5e5448b64dfbe7a80ac756c34adda686f01d40ec63b3e3ca6c3fd30cc5d60cbd49c4094521b89d980226a6c559ed6531ef384348ea10c04481ceb34fea87425e72da41e9339b6ce8c7c70e980a16ef50d52712bb24c9ec3716af1d463f56be17beb1eec99b375a3f3c3ce66810d56a5a406a3ecd0450de97b91c0336c55c87c6fa44b33cf5d91e871d4062ad617bdab1574846fa4290c11e751da1fab43b19699c8157722e2eb803b805d3f17f3e0097345f6b07271086b506925593368615b8ae0918e57d914b86c6a96ac0b40f38060771af7fd3753923f089c88ab0af330724b34a8989d1826188fa3528e07eca7b13589a2e66e0168ffce3fc1a0cb39ff72f9b0f98f253791936b9e2aa22d63b7c5a040e0b923d521032744bf28bd9bf38fcbf2656ba248011c089d9ab8f2e19248cf9986699f70157bdb688340308a459cf0a1ec5bb56d274deaa71b4becb8633497eb6457b96e338a660f60a8ea2f79a0014417e9d36f0a6b86e46ba19a222f3d0930476d925af133c242960b032709f079f6d3993c0496f415b9b97450026a70a06de2c8342414f5ec1b8279c17c0b8d426934c50823923fad7b6f5f934807b7ce82c8ba71a49dee94fdb76b4b62f95c8342533867ac0b6a122d89253c975c98f4f57ed2d2374c3a5edd242d82ff3fedfdead9d189ebc97fc3e0fe8819c448d68a07dc034c00192ca31bce65c3bdabbccaf93ae21239d24ac22517fbc7541ed641288760fe344c6c194d5f2e56daed94cdb72399d3481f1cd7c264990420d58ed100780c1a739d0b5c2cc1d5f672fa5eccbab789e61a539f83a4c56fdd41c0596aa862be4a51f451b36fddb37380c8bc77418905183e703e02edc65bcf590fdc58a64c47139878eb20b2234325f46491d64f0945ca27046207ef562710d53aa16a37623bc9158fc868d0356c425a405ee42308918cf1eb0dba15762f9b4ce47a1185d0b4eaae43aa653167d000ef4357072055bd3d2b69e12918d4e18bf91498e5bcee6fd162d2cd0a53c3347708d3d55aa4f28e102ee273c950f3a7411fe890dc1027d39c8eabb205884bcde1e0d084c0744a5ee49a5a9ec9c67f145348dc7cdf9e0d68fb64150dc77b7812219d197875692f4f2d0e5779d466ed9b206379b03c92963aa6c24a3313a0002b789c25d2edbc7b06f667c6521d9d3bab56b034e3b222c977db245fd9d17defe16d77b8a18c446702349e310e8bedd767266da2e6dfe543db2df8b7d9a238a3cc1c0e48c757e6c09332fe7ab784f7cd750bdac3cfaf1e80e7a3667d00fcbe7ae481c68f3823b9e5a8e2ebbde47a6abb974d300512bc70a415488cee4cea38f51c5eecc68f195714d05d28b6ba49f0f9c448cf2cc00ea4de70d2b1773649e1396c507646da61d2984d5ae87124a3a84559208e5dcfaad90b69c1d263517a4648ed288cb9898f664befdf6d6e121836c0fdb9f38fc92b11a3004964015a605153b6820b0e5a12c15d1fe5344aaa0d53f78fb6469b6ca764c686b8b6bb5b0cf866a3e37f214e2414b084aea8f81ca57dfcabd6c98e7ac203b3ac7e36af423cc6e7d343c319132c6692ed9e1e45265cfdb56ea72526d0c7c337878a03d85339cfba52957cf8093c684f2bee605b15949679c5d2c8eebc3478846f7d694aa8bc8dff835ce3d0329e85c1eeb1a43daf628c258297f27d52d3f9b4b815af9ee074208f2047b4374e55841d90bc66f20f0f0e290cf84a60413aac2aa044b7e8bd0b35a1eee6c97edfdc74c185a770c2530b1f2c872a0d5e51fd8edae576e2b3e5d93a21343924d380efcbab48d187aaa7f196a04eb2742695f40421dfb9e6b5bba339672396204962faf13d914521805febcc084dd9e32b3df99d2234dfd60bcb7dd008a5862297b8e3f1b2ff65fd2164dfcea3d3ecc7cdfe4c20cef8c5b99a42a7bc48ddbfc036890ceaa214449015f88084aa125d22add4db8286c1c5eaf150f71542a04701affa5da92a3524044304f0616e64168bf4fcfdc35d22e446ba67fef82fb7b377a27e3bdf9b9237a22290509152285c062c6e4a48c4ea68c3ac88dd8ab913014d1bd1c28d0e6dd5885b8752d12fc036e1aa2f4ace1c73c007eb4210dff7f73979d3b43f53d1fd4c97178bab7d75376927d470ea27e9e06d1d443a0ab4bdb05c78ae21eb708e68738994b2f0dd659b98c12523a8369f1d97b7cabff8e07d4449078590c1f975e95e811beaac8245118c9961b633a702696cefe5b558dd8fb5cbce46dc0db35afcbd26bc27e6f861101104d3164ed382cd62ed625264df8adc7d76181d68b6571bd25389aaa4c6851321bdef3ebf983e2a52224a6d5d19458a6a70db2ba4884c91de635d449349af3ffa733cb8b0c5ccfa296fd17dca1faf127e4c92f270f1bd22c1d23c9fbc11d2a4a704899cbee7ed747f4daee24b3ffece1de0f98de327c530793e0e95828d9c68d1c42404763f833654fdba4f2bd088eaadfad9bf68b84c0647dcba00ab43280dd59ef3cdfc415d44d2c7dfb4a0a173a1c876d3cf7d55879029e87f44b05d975d974d73e6421c3505015f9a442a98a830de3e5018e569974114ca4cb70ce6fb277bd45b4ee231b15476aa9f41401fb941c1251daadf43158bd0d3b21221fd412334328ecd6150f9a832d4af093380fb7d2b70628b37a5cf8eac4092add4f4b16a2c3b5e03ca75738e9cd64e9ffce89ae329705160e241e7815afbf6b6cc77ae94496d72fe734adf6cee33e6d1c648c67ad254aeb16e93c848f03ae59759fe6a7f3aa87d5af9d248db8d0cf5252ed44618248661f12a6365890f2ba7fd67ce22af67bd0619894752b92bbb20adf3ab0f15b942d8c230028125bb9cd045be446080884962908e444002109ae0be94dce6ea6a7a64381a31ded3c2810d5646947792fefbdc3e8a7f6c372f01937ebe9bf7b6ca171fa81dcdb2b50d264a4c835cf01fff64d3888d10fd2e6f33f6ab6d2a61dfb5cd7bfbdf6bf26f2820e80ceadaa607f10462b5a11daa595a4229958cdbd07d374d0b64870ef25f1f0a29fc7faf3dcc6af2ac1fb4133aea06c07caf3dd965357477127d2f58abcba22026be6e7929903e87422263926f428ca0e5278ce783494ee279d8750fefe5a0e3325233e539ea0cc4152bbbea82609e359fbb19855925efd96a99b57fbd1ad6824432c8975bba9f8881050ad4a577d22f11304e0d74c7a4476988d688b280409b6d23a7abde0bff43fa3e7269c7099d5b989135f23dc295a179a3a560d4b49ab8ab53f723cab1b74dd1e44905a09f17e34f8b3cc0ed439b7fe1183d0b2712acfdef5d5530a4445b6334083a588a2dad5c3ca98cec31ca1fe657653cd1d4f93ae98b993647f0f4a41c23411474ee9cd126f1df11108c42514d07f2bb1aa87f66ada4407054fa4de555c8c907e01e63d78c084a0c9034ba10c0f02b1373e117bf754ac75fecc90109f974bda1a1e05b3eb13a2894224922210c6f2aa07c5781138fa1209c41387806d26e670cf635e190d9cbaf8d088494dc2502bc096a095c92e150813e627482fadffd17201cc30b36c4f27689692c1e1c5c535baf0fcd2e6458ffaf24856c6c4158ac2639c4ba404c4936f96521c393a083ff8669fe290f1aaad5163cde8e3d398d7bc21d91eb02f0ae2a7059baad7f54b15deda4ef71bd056887f83cd6befd5dbf259ccbc533a3ac54ae8958b40adc648a7864c6ee45536fd29

private theorem joinIntervals {P : ℕ → Prop} {a m b : ℕ}
    (left : ∀ x, a ≤ x → x < m → P x)
    (right : ∀ x, m ≤ x → x < b → P x) :
    ∀ x, a ≤ x → x < b → P x := by
  intro x hlo hhi
  by_cases h : x < m
  · exact left x hlo h
  · exact right x (by omega) hhi

private def checkDivisors (a count : ℕ) : Bool :=
  (List.range' a count).all fun j => trialMultiple % (4*j+1) == 0

private theorem divisorInterval {a count : ℕ} (checked : checkDivisors a count = true) :
    ∀ j, a ≤ j → j < a + count → 4*j+1 ∣ trialMultiple := by
  intro j hlo hhi
  have hm := List.mem_range'_1.mpr ⟨hlo, hhi⟩
  exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp (List.all_eq_true.mp checked j hm))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_1 : ∀ j, 1 ≤ j → j < 257 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 1) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_257 : ∀ j, 257 ≤ j → j < 513 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 257) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_513 : ∀ j, 513 ≤ j → j < 769 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 513) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_769 : ∀ j, 769 ≤ j → j < 1025 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 769) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_1025 : ∀ j, 1025 ≤ j → j < 1281 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 1025) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_1281 : ∀ j, 1281 ≤ j → j < 1537 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 1281) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_1537 : ∀ j, 1537 ≤ j → j < 1793 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 1537) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_1793 : ∀ j, 1793 ≤ j → j < 2049 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 1793) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_2049 : ∀ j, 2049 ≤ j → j < 2305 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 2049) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_2305 : ∀ j, 2305 ≤ j → j < 2561 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 2305) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_2561 : ∀ j, 2561 ≤ j → j < 2817 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 2561) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_2817 : ∀ j, 2817 ≤ j → j < 3073 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 2817) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_3073 : ∀ j, 3073 ≤ j → j < 3329 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 3073) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_3329 : ∀ j, 3329 ≤ j → j < 3585 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 3329) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_3585 : ∀ j, 3585 ≤ j → j < 3841 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 3585) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_3841 : ∀ j, 3841 ≤ j → j < 4097 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 3841) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_4097 : ∀ j, 4097 ≤ j → j < 4353 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 4097) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_4353 : ∀ j, 4353 ≤ j → j < 4609 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 4353) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_4609 : ∀ j, 4609 ≤ j → j < 4865 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 4609) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_4865 : ∀ j, 4865 ≤ j → j < 5121 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 4865) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_5121 : ∀ j, 5121 ≤ j → j < 5377 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 5121) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_5377 : ∀ j, 5377 ≤ j → j < 5633 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 5377) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_5633 : ∀ j, 5633 ≤ j → j < 5889 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 5633) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_5889 : ∀ j, 5889 ≤ j → j < 6145 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 5889) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_6145 : ∀ j, 6145 ≤ j → j < 6401 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 6145) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_6401 : ∀ j, 6401 ≤ j → j < 6657 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 6401) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_6657 : ∀ j, 6657 ≤ j → j < 6913 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 6657) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_6913 : ∀ j, 6913 ≤ j → j < 7169 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 6913) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_7169 : ∀ j, 7169 ≤ j → j < 7425 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 7169) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_7425 : ∀ j, 7425 ≤ j → j < 7681 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 7425) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_7681 : ∀ j, 7681 ≤ j → j < 7937 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 7681) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_7937 : ∀ j, 7937 ≤ j → j < 8193 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 7937) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_8193 : ∀ j, 8193 ≤ j → j < 8449 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 8193) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_8449 : ∀ j, 8449 ≤ j → j < 8705 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 8449) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_8705 : ∀ j, 8705 ≤ j → j < 8961 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 8705) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_8961 : ∀ j, 8961 ≤ j → j < 9217 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 8961) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_9217 : ∀ j, 9217 ≤ j → j < 9473 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 9217) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_9473 : ∀ j, 9473 ≤ j → j < 9729 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 9473) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_9729 : ∀ j, 9729 ≤ j → j < 9985 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 9729) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_9985 : ∀ j, 9985 ≤ j → j < 10241 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 9985) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_10241 : ∀ j, 10241 ≤ j → j < 10497 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 10241) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_10497 : ∀ j, 10497 ≤ j → j < 10753 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 10497) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_10753 : ∀ j, 10753 ≤ j → j < 11009 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 10753) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_11009 : ∀ j, 11009 ≤ j → j < 11265 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 11009) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_11265 : ∀ j, 11265 ≤ j → j < 11521 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 11265) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_11521 : ∀ j, 11521 ≤ j → j < 11777 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 11521) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_11777 : ∀ j, 11777 ≤ j → j < 12033 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 11777) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_12033 : ∀ j, 12033 ≤ j → j < 12289 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 12033) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_12289 : ∀ j, 12289 ≤ j → j < 12545 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 12289) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_12545 : ∀ j, 12545 ≤ j → j < 12801 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 12545) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_12801 : ∀ j, 12801 ≤ j → j < 13057 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 12801) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_13057 : ∀ j, 13057 ≤ j → j < 13313 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 13057) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_13313 : ∀ j, 13313 ≤ j → j < 13569 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 13313) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_13569 : ∀ j, 13569 ≤ j → j < 13825 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 13569) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_13825 : ∀ j, 13825 ≤ j → j < 14081 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 13825) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_14081 : ∀ j, 14081 ≤ j → j < 14337 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 14081) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_14337 : ∀ j, 14337 ≤ j → j < 14593 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 14337) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_14593 : ∀ j, 14593 ≤ j → j < 14849 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 14593) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_14849 : ∀ j, 14849 ≤ j → j < 15105 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 14849) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_15105 : ∀ j, 15105 ≤ j → j < 15361 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 15105) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_15361 : ∀ j, 15361 ≤ j → j < 15617 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 15361) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_15617 : ∀ j, 15617 ≤ j → j < 15873 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 15617) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_15873 : ∀ j, 15873 ≤ j → j < 16129 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 15873) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_16129 : ∀ j, 16129 ≤ j → j < 16385 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 16129) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_16385 : ∀ j, 16385 ≤ j → j < 16641 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 16385) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_16641 : ∀ j, 16641 ≤ j → j < 16897 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 16641) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_16897 : ∀ j, 16897 ≤ j → j < 17153 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 16897) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_17153 : ∀ j, 17153 ≤ j → j < 17409 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 17153) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_17409 : ∀ j, 17409 ≤ j → j < 17665 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 17409) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_17665 : ∀ j, 17665 ≤ j → j < 17921 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 17665) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_17921 : ∀ j, 17921 ≤ j → j < 18177 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 17921) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_18177 : ∀ j, 18177 ≤ j → j < 18433 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 18177) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_18433 : ∀ j, 18433 ≤ j → j < 18689 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 18433) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_18689 : ∀ j, 18689 ≤ j → j < 18945 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 18689) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_18945 : ∀ j, 18945 ≤ j → j < 19201 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 18945) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_19201 : ∀ j, 19201 ≤ j → j < 19457 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 19201) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_19457 : ∀ j, 19457 ≤ j → j < 19713 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 19457) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_19713 : ∀ j, 19713 ≤ j → j < 19969 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 19713) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_19969 : ∀ j, 19969 ≤ j → j < 20225 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 19969) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_20225 : ∀ j, 20225 ≤ j → j < 20481 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 20225) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_20481 : ∀ j, 20481 ≤ j → j < 20737 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 20481) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_20737 : ∀ j, 20737 ≤ j → j < 20993 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 20737) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_20993 : ∀ j, 20993 ≤ j → j < 21249 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 20993) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_21249 : ∀ j, 21249 ≤ j → j < 21505 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 21249) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_21505 : ∀ j, 21505 ≤ j → j < 21761 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 21505) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_21761 : ∀ j, 21761 ≤ j → j < 22017 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 21761) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_22017 : ∀ j, 22017 ≤ j → j < 22273 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 22017) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_22273 : ∀ j, 22273 ≤ j → j < 22529 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 22273) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_22529 : ∀ j, 22529 ≤ j → j < 22785 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 22529) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_22785 : ∀ j, 22785 ≤ j → j < 23041 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 22785) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_23041 : ∀ j, 23041 ≤ j → j < 23297 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 23041) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_23297 : ∀ j, 23297 ≤ j → j < 23553 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 23297) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_23553 : ∀ j, 23553 ≤ j → j < 23809 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 23553) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_23809 : ∀ j, 23809 ≤ j → j < 24065 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 23809) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_24065 : ∀ j, 24065 ≤ j → j < 24321 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 24065) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_24321 : ∀ j, 24321 ≤ j → j < 24577 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 24321) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_24577 : ∀ j, 24577 ≤ j → j < 24833 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 24577) (count := 256) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem divisors_24833 : ∀ j, 24833 ≤ j → j < 25000 → 4*j+1 ∣ trialMultiple :=
  divisorInterval (a := 24833) (count := 167) (by decide +kernel)

private theorem trialMultiple_dvd : ∀ j, 1 ≤ j → j < 25000 → 4*j+1 ∣ trialMultiple :=
  (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals divisors_1 (joinIntervals divisors_257 divisors_513)) (joinIntervals divisors_769 (joinIntervals divisors_1025 divisors_1281))) (joinIntervals (joinIntervals divisors_1537 (joinIntervals divisors_1793 divisors_2049)) (joinIntervals divisors_2305 (joinIntervals divisors_2561 divisors_2817)))) (joinIntervals (joinIntervals (joinIntervals divisors_3073 (joinIntervals divisors_3329 divisors_3585)) (joinIntervals divisors_3841 (joinIntervals divisors_4097 divisors_4353))) (joinIntervals (joinIntervals divisors_4609 (joinIntervals divisors_4865 divisors_5121)) (joinIntervals divisors_5377 (joinIntervals divisors_5633 divisors_5889))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals divisors_6145 (joinIntervals divisors_6401 divisors_6657)) (joinIntervals divisors_6913 (joinIntervals divisors_7169 divisors_7425))) (joinIntervals (joinIntervals divisors_7681 (joinIntervals divisors_7937 divisors_8193)) (joinIntervals divisors_8449 (joinIntervals divisors_8705 divisors_8961)))) (joinIntervals (joinIntervals (joinIntervals divisors_9217 (joinIntervals divisors_9473 divisors_9729)) (joinIntervals divisors_9985 (joinIntervals divisors_10241 divisors_10497))) (joinIntervals (joinIntervals divisors_10753 (joinIntervals divisors_11009 divisors_11265)) (joinIntervals (joinIntervals divisors_11521 divisors_11777) (joinIntervals divisors_12033 divisors_12289)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals divisors_12545 (joinIntervals divisors_12801 divisors_13057)) (joinIntervals divisors_13313 (joinIntervals divisors_13569 divisors_13825))) (joinIntervals (joinIntervals divisors_14081 (joinIntervals divisors_14337 divisors_14593)) (joinIntervals divisors_14849 (joinIntervals divisors_15105 divisors_15361)))) (joinIntervals (joinIntervals (joinIntervals divisors_15617 (joinIntervals divisors_15873 divisors_16129)) (joinIntervals divisors_16385 (joinIntervals divisors_16641 divisors_16897))) (joinIntervals (joinIntervals divisors_17153 (joinIntervals divisors_17409 divisors_17665)) (joinIntervals divisors_17921 (joinIntervals divisors_18177 divisors_18433))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals divisors_18689 (joinIntervals divisors_18945 divisors_19201)) (joinIntervals divisors_19457 (joinIntervals divisors_19713 divisors_19969))) (joinIntervals (joinIntervals divisors_20225 (joinIntervals divisors_20481 divisors_20737)) (joinIntervals divisors_20993 (joinIntervals divisors_21249 divisors_21505)))) (joinIntervals (joinIntervals (joinIntervals divisors_21761 (joinIntervals divisors_22017 divisors_22273)) (joinIntervals divisors_22529 (joinIntervals divisors_22785 divisors_23041))) (joinIntervals (joinIntervals divisors_23297 (joinIntervals divisors_23553 divisors_23809)) (joinIntervals (joinIntervals divisors_24065 divisors_24321) (joinIntervals divisors_24577 divisors_24833)))))))

private def HasWitness (p : ℕ) : Prop :=
  p.Prime → ∃ h : ℕ, 0 < h ∧ 2*h^2 ≤ p ∧ (p^2+4*h^2).Prime

private theorem primeOfGcd {p h : ℕ} (hp : p.Prime) (hlo : 10000 < p) (hhi : p ≤ 100000)
    (hpos : 0 < h) (hb : 2*h^2 ≤ p) (hgcd : (p^2+4*h^2).gcd trialMultiple = 1) :
    (p^2+4*h^2).Prime := by
  by_contra hnp
  obtain ⟨q, hq, hqp, hqmod, hqdvd⟩ :=
    GaussianSieve.exists_split_prime_dvd_of_not_prime hp (by omega) hpos hb hnp
  have hqge := hq.two_le
  have hform : 4*(q/4)+1 = q := by omega
  have hdiv := trialMultiple_dvd (q/4) (by omega) (by omega)
  rw [hform] at hdiv
  have hbad := Nat.dvd_gcd hqdvd hdiv
  rw [hgcd, Nat.dvd_one] at hbad
  omega

/-- Odd entries encode a proper divisor. Even entries encode a witness height. -/
private def checkEntry (p entry : ℕ) : Bool :=
  let value := entry / 2
  if entry % 2 == 1 then
    2 ≤ value && value < p && p % value == 0
  else
    0 < value && 2 * value ^ 2 ≤ p && (p ^ 2 + 4 * value ^ 2).gcd trialMultiple == 1

private theorem checkEntry_sound {p entry : ℕ} (hlo : 10000 < p) (hhi : p ≤ 100000)
    (checked : checkEntry p entry = true) : HasWitness p := by
  intro hp
  simp only [checkEntry] at checked
  split at checked
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at checked
    have hdvd := Nat.dvd_of_mod_eq_zero checked.2
    exact ((Nat.prime_def_lt'.mp hp).2 _ checked.1.1 checked.1.2 hdvd).elim
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at checked
    exact ⟨entry/2, checked.1.1, checked.1.2,
      primeOfGcd hp hlo hhi checked.1.1 checked.1.2 checked.2⟩

private def checkRun : ℕ → List ℕ → Bool
  | _, [] => true
  | i, entry :: entries => checkEntry (10001 + 2*i) entry && checkRun (i+1) entries

private theorem checkRun_sound {a : ℕ} {entries : List ℕ} (checked : checkRun a entries = true) :
    ∀ i, a ≤ i → i < a + entries.length → i < 45000 → HasWitness (10001 + 2*i) := by
  induction entries generalizing a with
  | nil =>
    intro i ha hb _
    simp only [List.length_nil, Nat.add_zero] at hb
    omega
  | cons entry entries ih =>
    simp only [checkRun, Bool.and_eq_true] at checked
    intro i ha hb hr
    by_cases heq : i = a
    · subst i
      exact checkEntry_sound (by omega) (by omega) checked.1
    · simp only [List.length_cons] at hb
      exact ih checked.2 i (by omega) (by omega) hr

/-- Each certificate entry fits in ten bits. -/
private def unpack (count packed : ℕ) : List ℕ :=
  (List.range count).map fun i => (packed >>> (10*i)) % 1024

private theorem witnessInterval {a count packed : ℕ} (hhi : a+count ≤ 45000)
    (checked : checkRun a (unpack count packed) = true) :
    ∀ i, a ≤ i → i < a + count → HasWitness (10001 + 2*i) := by
  intro i ha hb
  apply checkRun_sound checked i ha
  · simpa [unpack] using hb
  · omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_0 : ∀ i, 0 ≤ i → i < 256 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 0) (count := 256) (packed := 0xbc0703c0b01c060280702c0f01c230300705c5f01c0202c0712c2701c0b020070681601c0c03c070fc0b01c6b05c0702c0201c060080703c2301c1702c070ec0f01c0b32c070184b01c270280706c0b01c0f30c0702c1701c0a03c0715c1b01c0202c0705c9f01c0b0080703c0201c02028070bc0b01c0608c0702c0c01c1b05c070200601c0f02c0714c0a01c0b03c0709c5701c0a018070200b01c3f0180702c0a01c4b020070700f01c3b02c0706c6b01c0b0580705c2301c0f038071dc0b01ccb03c0702c0a01c2f1ec0708c1401c0202c0703c0601c0b028070600f01c170180724c0b01c140100702c0201c0f06c071ac3b01c8702c070881701c0b048070382f01c080280703c0b01c230780702c0f01c10070070ec0401cb302c0709c1b01c0b05c070180201c9f03c0712c0b01c1715c0702c2301c0e0200703c93)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_256 : ∀ i, 256 ≤ i → i < 512 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 256) (count := 256) (packed := 0x24ccf01c2f02c0703ccb01c0b0580708c0f01c020ec070580b01c9f0400702c0a01c0f05c0709cc301c0c02c0717c0a01c0b0fc070400201c1b08c0703c0b01c871ec0702c0f01c0606c070781701c2302c070380401c0b0200705c9301ca703c070300b01c100100702c1201c270580703c4b01c1602c070100f01c0b27c070fc3b01c1709c0732c0b01c0f0600702c5701c1403c0714c2201c1b02c070401701c0b17c0703c3f01c0c06c0705c0b01c2f0180702c0801c0a08c070308f01c0f02c070680601c0b03c0706c2701c23028070580b01c171dc0702c1b01c5f028070300f01c0c02c070102f01c0b0ec070181701c0f040070300b01c1b03c0702c0201ccf030070bc0e01c0c02c0703c1401c0b09c0723c0f01cc305c070080b01c770100702c7b01c0f1ac0706ca701c5302c070100e01c0b08c0721c1b01c08)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_512 : ∀ i, 512 ≤ i → i < 768 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 512) (count := 256) (packed := 0x1c2706c070300b01c530400702c3b01c2312c070300f01c0202c070280601c0b0200706c2f01c0f010070300b01c9303c0702c1b01cd7008070282301c0a02c0703c1701c0b0080709c0f01ccb0100705c0b01c1b0500702c1e01c0f1dc070282701c3f02c0729c1801c0b05c0712c5301c020600703c0b01c1708c0702c0f01c0a17c0706c1a01c0202c070185701c0b2cc070101701c2f03c070200b01c3b0100702c0c01c7709c0703c0a01c0a02c070180f01c0b050070282301c5f05c0733c0b01c0f06c0702c0801c1703c0708c2f01c0202c0709c8701c0b1ac0703c0801c020400706c0b01c060280702c2701c0423c0705c1b01c0f02c070183f01c0b03c070380c01c0814c070ec0b01c2305c0702c0c01c1b050070300f01c1702c070181001c0b06c070680a01c0f15c070280b01c7b03c0702c1701c5302007)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_768 : ∀ i, 768 ≤ i → i < 1024 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 768) (count := 256) (packed := 0x3c070c80401c0c02c071ac2f01c0b05c0703c7b01c53018070080b01c1706c0702c8701c27008070bc0601c0f02c070101001c0b03c070101701c0a08c0706c0b01c100180702c1401c9f008070200f01c2302c0715c0601c0b0280724c0201c0f05c070200b01cdb03c0702c3f01c17048070083b01c8f02c0703c2301c0b06c070100f01c08018070200b01c041ac0702c0a01c0f0480705c0401c5f02c0706c1801c0b008070401e01c7b27c0703c0b01c2705c0702c0f01c3f08c070307701c1702c070504b01c0b09c070181e01c1b03c070bc0b01c240380702c1701c1e06c0703c0a01c1202c0705c0f01c0b35c072cc0201c571ec0709c0b01c0f33c0702c1e01c3b03c071dc0a01c2002c0708c1b01c0b14c0703c2001c1621c070280b01c4b0380702c8f01c2f15c070fc1701c0f02c070682201c0b03c0705ca7)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_1024 : ∀ i, 1024 ≤ i → i < 1280 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 1024) (count := 256) (packed := 0x9c3b01c0203c070200b01c100680702ca701c170280703c2701c0c02c070500f01c0b030070ec1201c1b010070480b01c0f0280702c0201c4b03c0705c2301c0c02c070287701c0b0bc0703c2a01c120fc0708c0b01c0605c0702c3001c0609c0727c0401c0f02c070181b01c0b03c070180201c082cc0729c0b01c5f08c0702c1701c6b028070080f01c1b02c0705c2c01c0b0c00730cdb01c0f06c070fc0b01c0a03c0702c2701c0405c0723c2401c3002c0703c0401c0b0080706c0f01c080180712c0b01c220500702c1b01c0f0e80708c1701c2702c070103b01c0b0200705c3001cb324c0703c0b01c1b09c0702c0f01c570bc070200e01c1202c070ec1401c0b008071ec6b01c1703c0721c0b01c230100702c0c01c0a0080703c1801c1402c0735c0f01c0b15c0717c1b01c0a0280705c0b01c0f0fc0702c2301c14)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_1280 : ∀ i, 1280 ≤ i → i < 1536 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 1280) (count := 256) (packed := 0x1c0f24c070084b01c1702c070fc0401c0b0200706c0c01c0229c0703c0b01c3b17c0702c0f01c04120070481401c5302c0705c3f01c0b008070102701c1603c070080b01c1b0180702c0201c2f05c0703c0601c2302c0721c0f01c0b008070381401c4b050070500b01c0f0780702c0801c1003c0706c1701c9f02c071ec2301c0b09c0703c1b01c1623c070ec0b01c2212c0702c5301c0632c070280401c0f02c070bc0401c0b03c070288701c170380709c0b01c0606c0702c6b01ce308c070500f01c0202c0714c1701c0b050070105f01c0f0ec0705c0b01c1003c0702c1401c8f30c070781b01c0a02c0703c1401c0b05c070fc0f01c27078071ac0b01c170100702c0201c0f0080717c1001c3202c0708c9301c0b06c070401701c120180703c0b01c0e15c0702c0f01c0414c070082f01c1c02c0706c0401c0b08c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_1536 : ∀ i, 1536 ≤ i → i < 1792 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 1536) (count := 256) (packed := 0x8c0712c1401c0f14c070480b01c8f03c0702c2001c2309c070ec1701c0a02c0703ca701c0b0300705c0f01c021dc0706c0b01c2f0600702ccf01c0f0300730c1b01c0802c0709c1801c0b0080715c3001c170100703c0b01c102cc0702c0f01c1b0ec070fc0a01c1402c070181701c0b06c070100201c7703c0705c0b01c1008c0702c5701c3b0480703c3f01c2702c0706c0f01c0b05c070100c01c87088070700b01c0f09c0702c1601c0403c071ac5f01c0802c07010c301c0b12c0703c1701c1b0bc070980b01cb30280702c3b01c0406c0708c2801c0f02c0732c1e01c0b03c070500801c9305c0717c0b01c5721c0702c9f01c17028070280f01c0202c070501b01c0b008070187701c0f028070200b01c2303c0702c2f01c270200705c1801c1b02c0703c1401c0b030070100f01c4606c070bc0b01ccf05c0702c23)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_1792 : ∀ i, 1792 ≤ i → i < 2048 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 1792) (count := 256) (packed := 0x2c2301c93008070300401c0f02c070781701c0b03c0708c0201c1b0600705c0b01c2732c0702c0c01c0406c0712c0f01cd702c070102c01c0b05c070381201c0f08c0723c0b01c1703c0702cb301c7b028070302f01c2302c0703c1b01c0b24c071ac0f01c140180709c0b01c060fc0702c0a01c0f030070281801c1b02c070ec2301c0b0a0070280201c0205c0703c0b01ca70180702c0f01c171ec0736c0401ccb02c070100401c0b0bc0706c5301c2703c070080b01c4b0180702c1b01c1008c0703c1001c2f02c0717c0f01c0b028070400a01c23028071dc0b01c0f05c0702c3f01c0403c070080601c1702c070601a01c0b23c0703c1201c0c068070080b01c0a0a00702c1701c0a27c0706c2701c0f02c0705c1001c0b03c070bc1b01c0815c070480b01c6b0600702c1401c3f05c071ec0f01c5202c07068d701c0b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_2048 : ∀ i, 2048 ≤ i → i < 2304 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 2048) (count := 256) (packed := 0x1c0b08c0706c1701c12068070ec0b01c0f1ec0702c1b01c2303c070200a01c0802c070600601c0b0480703c0a01c0205c0724c0b01c1b0180702c2f01c172cc070702301c0f02c0715c0601c0b03c070183f01c530ec0708c0b01c0609c0702cc301c100200705c0f01c0802c070385f01c0b030070501b01c0f090070980b01c0403c0702c4b01c0e0700709c9301c1702c0703c0a01c0b1ac0729c0f01c3f38c070200b01c0406c0702c1701c0f028070201001ccf02c0705c5301c0b0780727c2301c020fc0703c0b01c0a36c0702c0f01c2705c0708c1b01c6b02c070100e01c0b020070ec2f01c5703c0714c0b01c0a1dc0702c7b01c1b0080703c1701c0a02c070bc0f01c0b06c0705c0801c0812c070fc0b01c0f0180702c1201c0403c070589f01c8702c0706c8f01c0b0ec0703c2701c1733c070080b01c770bc07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_2304 : ∀ i, 2304 ≤ i → i < 2560 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 2304) (count := 256) (packed := 0x6c0702c0f01c3b0080705c0401c3f02c070189f01c0b0280708c1201c0803c0706c0b01c1805c0702c0a01ccb14c0703c1b01c1702c070100f01c0b29c070bc1201c3408c0715c0b01c0f1ac0702c1701c1b03c070488f01c2302c0705c0a01c0b06c0703c0201c27010070300b01c870680702cdb01c0605c070a85701c0f02c0706c2301c0b03c0717c0201c6b088070080b01c2f0500702cd701c06020072cc0f01ca702c070403f01c0b0300705c4b01c0f0b0070200b01c0e03c0702c0201c7706c0738c2701c0802c0703c2f01c0b020070500f01c17018070080b01c3b0680702c0801c0f020070bc0401c0a02c070181701c0b0280714c0201c0817c0703c0b01c7b0780702c0f01c4b09c070486b01c1b02c0708c0401c0b05c0735c0801c1603c0730c0b01c170180702c1601c220980703c0e01c5f02c0709c0f)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_2560 : ∀ i, 2560 ≤ i → i < 2816 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 2560) (count := 256) (packed := 0x3c0601c0b08c070280f01c1b21c070280b01c1809c0702c3f01c0f05c070200e01c4b02c070bc0401c0b27c070385f01ccf0180703c0b01c1814c0702c0f01c6b0200709c1701c7702c070781b01c0b12c0705c1401c0803c0708c0b01ce30bc0702c0a01c3f0500703c0e01c1b02c070180f01c0b008070685701c1706c070480b01c0f08c0702c0201c2703c0724c1001cb302c070401701c0b0300703c1401c0209c0705c0b01c040280702c1b01c0a33c0721c2f01c0f02c070680601c0b03c070102301c021ec070280b01c170380702c5301c100580708c0f01c1202c070680a01c0b050070101701c0f32c0727c0b01c0403c0702c0a01cc30080706c3f01c0a02c0703c8701c0b0bc070380f01c0c05c070300b01c2315c0702c0801c0f0ec071dc0601c2f02c0736c2801c0b09c070181e01c4b0280703c0b01c0e)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_2816 : ∀ i, 2816 ≤ i → i < 3072 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 2816) (count := 256) (packed := 0x1c1a0380702c1b01cff020070bc0f01c8f02c07068b301c0b0300708c1201c0f010070480b01c1b03c0702c0801c04008070280601c1202c0703c1701c0b1ec0715c0f01c1608c0705c0b01c4b29c0702c8701c0f0980706c0401c2302c070107701c0b05c0709c1b01c020380703c0b01c170100702c0f01c5312c0735c2701c0c02c072cc2301c0b020070c81701c0c03c070a80b01c3806c0702c2f01c140500703c0601c0c02c071dc0f01c0b0ec07018cb01ca705c0706c0b01c0f17c0702c8f01c1703c070081b01c0202c0730c0601c0b0200703c2001c23038070200b01c570fc0702c0a01c1b0580705c0401c0f02c0709c0a01c0b03c070401c01c0a010070280b01c9f05c0702c2701c2f38c0714c0f01c1702c0706c3b01c0b020070287b01c0f0c8070080b01c1803c0702c1701c0e058070c80601c2702c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_3072 : ∀ i, 3072 ≤ i → i < 3328 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 3072) (count := 256) (packed := 0x2c070a01001c0b05c0703cff01c020100706c0b01c170500702c4b01c23008070501b01c0f02c0717c6b01c0b03c071dc1701c1c24c070280b01c040ec0702c1201c1b0500723c0f01c2f02c071ec0601c0b06c07068a701c0f05c0708c0b01c3b03c0702c1e01c17028071ac0601c0a02c0703c5701c0b32c0736c0f01c08118070200b01c5308c0702c1c01c0f0080705c0e01c0c02c070187b01c0b17c070bc2701c1b12c0703c0b01c1805c0702c0f01c1406c070201001c1702c0729c0401c0b1dc070502301c0803c070ec0b01c270280702c1701c5f0bc0703c0e01c5702c0705c0f01c0b09c0724c5301c081ac070080b01c0f23c0702c0c01c1e03c0712cdb01c1b02c070601401c0b0300703c1c01c3f06c0709c0b01c2330c0702c0a01c040c8070081701c0f02c0733c2701c0b03c0705cd701c3b0fc0721c0b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_3328 : ∀ i, 3328 ≤ i → i < 3584 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 3328) (count := 256) (packed := 0x480b01d070100702c2301c1706c0703c7b01c0802c0712c0f01c0b0080708c0c01cdb23c070080b01c0f0100702c1201c2f03c0705c2701c1e02c0715c1b01c0b38c0703c4b01c0a08c070200b01c1405c0702c0801c06058070ec0401c0f02c070c89301c0b03c072cc2f01c2006c070580b01c100680702c1701c8f09c070200f01c3f02c0705c2301c0b0080706c0201c0f018070780b01c1003c0702c1b01c4b05c070201001c7b02c0703c1801c0b0c0070100f01c5f0780732c0b01c1b0bc0702c2701c0f08c070081701ce302c070280e01c0b0280705c8701c230380703c0b01c6b35c0702c0f01ccf0300706cc301c2702c070fc5301c0b008070181b01c1703c070500b01c0409c0702c3b01c3c15c0703c2f01c9302c0708c0f01c0b048070407701c160400705c0b01c0f06c0702c3c01c9f03c0709c1001c02)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_3584 : ∀ i, 3584 ≤ i → i < 3840 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 3584) (count := 256) (packed := 0x1c1702c0714c1a01c0b08c070280c01cff09c0703c0b01c1b0fc0702c0f01c23028070708701c9f02c0705c0a01c0b0ec070181201c9303c0715c0b01c040180702c2001c1405c0703c2301cc302c070600f01c0b1ac070601b01cb317c0708c0b01c0f0180702ca701c1403c070bc1701c1402c070402801c0b0200703c0201ccb018070280b01c2706c0702c3f01c0a24c07048d701c0f02c070103b01c0b03c070380801c170bc0706c0b01c0e3fc0702c1401c24020070200f01c0a02c070ec1701c0b30c070102301c0f0380705c0b01c0603c0702c1e01c1b0780708c0a01c0202c0703c2701c0b05c070280f01c14010071dc0b01c1712c0702c2f01c0f0fc071ec5301c0202c0706c5f01c0b15c070181701c270b00703c0b01c2321c0702c0f01c0402007058cf01c3b02c070100601c0b0280714cb301c1b03c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_3840 : ∀ i, 3840 ≤ i → i < 4096 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 3840) (count := 256) (packed := 0x400706c0b01c1003c0702c2301c0a12c0714c1701c8702c0703c0401c0b0080705c0f01c16028070580b01c420280702c7701c0f09c0715c2f01c1c02c0727c0601c0b06c0732c0201c1708c0703c0b01c180780702c0f01c0a030070300401c2302c0706c1701c0b21c0712c5701c1403c0705c0b01c5f14c0702c2701c040080703c1801c0c02c070600f01c0b05c070401c01c1b0ec0741c0b01c0f0500702c9f01c0e03c070081a01c2702c070103201c0b0080703c1701c3b038070fc0b01c1409c0702c7b01cd708c070086b01c0f02c070881b01c0b03c070180201c2305c070080b01c8f33c0702c5f01c170200709c0f01c1b02c070280a01c0b030070bc3b01c0f06c0736c0b01c0e03c0702c5301c100200705ce301c0202c0703c3801c0b12c0706c0f01c022cc070c80b01c3f05c0702c1b01c0f0bc070200a)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_4096 : ∀ i, 4096 ≤ i → i < 4352 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 4096) (count := 256) (packed := 0x1dc1401c0f02c070501701c0b03c070182701c8f0100705c0b01c2217c0702c2f01c230ec0733c0f01c1c02c070fc1b01c0b05c0715c1401c0f12c070bc0b01c1703c0702c0c01c3b030070702301c1b02c0703c3f01c0b09c0721c0f01c0206c0708c0b01c060100702c5701c0f30c070200e01c2a02c0735ca701c0b0280706c6b01c0a05c0703c0b01c0a08c0702c0f01c171dc0712c1001c0a02c070782701c0b04807018cf01c0203c070200b01c1b38c0702c0a01c5327c0703c0e01c0802c071ac0f01c0b0fc070402301c27010070200b01c0f05c0702c0801c7703c0706c0e01c1702c070bc0401c0b24c0703c1b01c0a028070480b01c0e0ec0702c1701c180200717ccb01c0f02c0705c0401c0b03c0709c0201c0c0600723c0b01c2306c0702c0801c0405c070200f01c2a02c070510701c0b36c070383f01c0f)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_4352 : ∀ i, 4352 ≤ i → i < 4608 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 4352) (count := 256) (packed := 0x1c02038070080b01c0f24c0702c2301c3f03c070081801cff02c0709c3b01c0b0080703c0a01cd705c0714c0b01c0a0400702c2701c170fc0706c0601c0f02c070ecc301c0b03c0723c1b01c7b08c070280b01c100600702c1201c1e0bc0705c0f01c2302c070185701c0b44c0727c0801c0f018071ac0b01c2f03c0702c0201c1a29c070fc0401c1702c0703c2301c0b14c070100f01c021ec0706c0b01c870100702c1701c0f0c80709c1b01c3b02c0705c2f01c0b3fc070281c01c1e0280703c0b01c530100702c0f01c1b05c070bc9f01c5702c0738c2401c0b06c07010db01c2303c0717c0b01ca70180702c4b01c2721c0703c1701c3f02c0706c0f01c0b0080705c2001c1609c070480b01c0f2cc0702c0201d1303c070ec9301c0202c0708c0401c0b0280703c5301c17010071ec0b01cc30280702c0c01c6b06c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_4608 : ∀ i, 4608 ≤ i → i < 4864 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 4608) (count := 256) (packed := 0x200705c1b01c0802c070bc0401c0b08c070780201c5f03c070080b01c2405c0702ccf01c1b23c0703c0401c1702c0715c0f01c0b06c0714c9301c3b21c0709c0b01c0f0bc0702c1701c0a03c070282301c0202c0705c2701c0b0200703c0c01c2f0180708c0b01c3f0380702c0a01ce305c070080401c0f02c070107701c0b03c0741c3b01c1b36c070200b01c0608c0702ccb01c1806c070200f01c0802c070181801c0b0480705c0801c0f1ac070080b01c1403c0702c0c01c0e008070a80401c1c02c0703c1b01c0b0300709c0f01c170c8070080b01c280280702c1401c0f35c0708c2701c1b02c0712c1701c0b0bc0729c7b01c0206c0703c0b01d170100702c0f01c0a15c0730c1a01c2f02c0732c0401c0b05c0706c4b01c0203c070580b01c170280702c1b01c0409c0703c8f01c1402c070780f01c0b17c0701017)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_4864 : ∀ i, 4864 ≤ i → i < 5120 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 4864) (count := 256) (packed := 0x12c0f01c0a0180738c0b01c930400702c2301c0f05c072cc2401c2702c071ec1b01c0b0280708c0c01c080bc0703c0b01c1409c0702c0f01c1e028070801701c1b02c0714c1001c0b0700705c1201c1603c070280b01c1e32c0702c8f01c0a1ac0703c5701c2302c070500f01c0b0200706c3f01c17028070280b01c0f0ec0702c1b01c0a03c070200a01c4b02c070401701c0b29c0703c0801c520180705c0b01c1b0100702c1201c2714c070200e01c0f02c0723c0e01c0b03c073fc2a01c3f09c070080b01c170400702c1401c5708c0706c0f01ccb02c070380e01c0b1dc0733c1701c0f0fc070480b01c1003c0702c0201c2f2cc070580601ca702c0703c9f01c0b15c070180f01c0c05c070ec0b01c2e06c0702c0a01c0f17c0724d0701c0202c0708c6b01c0b030070282f01c020680703c0b01c270280702c0f01cdb)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_5120 : ∀ i, 5120 ≤ i → i < 5376 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 5120) (count := 256) (packed := 0x1c0a028070780f01cb302c070102701c0b08c070100201c0f45c070580b01cff03c0702c0a01c2344c0706c1a01c2f02c0703c1701c0b0e80724c0f01c2735c0705c0b01c040280702c5f01c0f0580714c2301c6b02c070284b01c0b05c070405701c0c1dc0703c0b01c1706c0702c0f01c8741c070203b01c7b02c070502401c0b0200709c1701c1c03c0706c0b01c0608c0702c9301c040080703c1b01ccf02c070fc0f01c0b048070681201c7705c0730c0b01c0f14c0702ce301c1703c070300401cd702c070103f01c0b06c0703c2301d13018070480b01c2f0600702c0a01c0409c0705cb301c0f02c0706c0e01c0b03c070280a01c0817c070300b01c0a05c0702c1401c3b048070200f01c1702c0709c2f01c0b27c071ac0201c0f33c070080b01c2303c0702c1701c1a06c070bc0601c5f02c0703c0601c0b0fc07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_5376 : ∀ i, 5376 ≤ i → i < 5632 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 5376) (count := 256) (packed := 0x5c0703c3b01c6b27c070080b01c1721c0702c2301c1b0500709c1801c0f02c07040ff01c0b03c0708c1701c08018070300b01c770880702c3f01c141ec070080f01c1402c0706c0601c0b020070382f01c0f05c0712c0b01c0403c0702c5701c170200717c1e01c2302c0703c1401c0b0ec0735c0f01c1b09c070500b01c1e0500702c4b01c0f06c0705c6b01cdb02c070882301c0b048070100801c020400703c0b01c0e05c0702c0f01d170fc070700401c1702c0721c1b01c0b030070902701c2f03c070480b01c570600702c1701c0e08c0703c1001c1b02c0705c0f01c0b008070680801c2306c070200b01c0f0280702c0201c5303c070fc2f01c0202c070ec0401c0b09c0703c8701ca712c071dc0b01c5f36c0702c1b01c0e0080723c1701c0f02c0708c0e01c0b03c0705c9f01c140100709c0b01c1b0100702c1c)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_5632 : ∀ i, 5632 ≤ i → i < 5888 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 5632) (count := 256) (packed := 0x2c0801c170480703c5f01c1202c070380f01c0b08c070101401ccf0fc070200b01c0f12c0702c0801c2303c0705c0a01c1b02c0736c2f01c0b0300703c6b01c0206c0717c0b01c1005c0702c7701c04050070bc2301c0f02c0730c5701c0b03c0706c1601c200180708c0b01c140b80702c1701c0e0200738c0f01c0802c0705c1401c0b008070900801c0f0bc070ec0b01c1b03c0702c7b01c0a05c070280601c1202c0703d1301c0b028070680f01c12078070700b01c0417c0702cdb01c0f0280706c1701c5702c0709cb301c0b14c0705c1b01c1c0ec0703c0b01c3f0280702c0f01c9f0200708c0601c1602c070289301c0b008070281201c1703c070bc0b01c5306c0702d0701c4b0c80703c2201c2702c0729c0f01c0b028070400801c2632c0705c0b01c0f09c0702cd701c7b03c070081b01c2602c072cc0401c0b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_5888 : ∀ i, 5888 ≤ i → i < 6144 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 5888) (count := 256) (packed := 0x1c0b098070101e01c0a0680703c0b01ce30500702c0f01c270200706c2f01c4b02c0705c0e01c0b23c0708c1b01cc303c071ac0b01d2b27c0702c0c01c0605c0703c5301c8702c070880f01c0b12c070180801c0208c070780b01c0f06c0702c0201c0a03c070501701c2302c070100401c0b0bc0703c2701c340100706c0b01c8f0500702c0201c3b008070481b01c0f02c070782301c0b03c070281201c17028070580b01c2730c0702c1c01c1b1dc070280f01c0202c070281701c0b06c070fc0801c0f3fc0705c0b01c0403c0702c3b01c5f08c070584b01c0802c0703c2e01c0b05c070bc0f01c230180709c0b01c171ec0702c0a01c0f15c0727c0e01d0702c071582701c0b080070181701c1b0380703c0b01c040100702c0f01ca706c0745c3c01c0c02c0708ce301c0b020070608f01c2703c070800b01c2f0ec07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_6144 : ∀ i, 6144 ≤ i → i < 6400 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 6144) (count := 256) (packed := 0x3c0702c2f01c1b008070201701c0202c0703c1001c0b06c0705c0f01c7b028070bc0b01c220380702cff01c0f028070fc0401c0202c0706c1a01c0b24c070100201c170680703c0b01c4b0180702c0f01c1009c0741c2301d1702c070101701c0b020070280201c1b03c0705c0b01c060100702c0201c2f06c0703cc301c7702c0709c0f01c0b05c0721cd701c08010070280b01c0f08c0702c2701c0a03c070302401c3f02c070181b01c0b32c0703c1701c5f0280723c0b01c044ac0702ca701c5738c070200401c0f02c070bc0401c0b03c0712c2301c0205c070480b01c0609c0702c0201c1714c0708c0f01c3b02c0724c1001c0b15c0706c1601c0f018071ec0b01c1403c0702c1b01c0a0080705c7701c9f02c0703c0e01c0b008072cc0f01c2f44c0729c0b01c1b05c0702c6b01c0f008070283b01c1702c070383f)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_6400 : ∀ i, 6400 ≤ i → i < 6656 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 6400) (count := 256) (packed := 0x101701c0b03c070bc0a01c080600705c0b01c3f0380702c2301c381ac0715c0f01c1b02c070188701c0b05c0708c2701c0f06c070200b01c1703c0702d1701c180bc070081a01c0a02c0703c1401c0b30c0706c0f01c0208c070080b01c270180702c1b01c0f27c070209301c2302c07068cb01c0b09c071ec0801c3b05c0703c0b01c1b0380702c0f01c170500714c0601c5f02c070102301c0b030070100201c0803c0709c0b01c1a0880702c3f01c220480703c1801c1c02c070100f01c0b0080736c1b01c1c29c073fc0b01c0f05c0702c0c01ccf03c070500401c1702c071dc6b01c0b0080703c0a01c230bc0732c0b01c0406c0702c1701c3f0980712c0601c0f02c0705c5f01c0b03c0744c0c01cb30380706c0b01c060100702c0a01c9305c071ac0f01c5302c0708c4b01c0b0ec0709c1201c0f028070080b01d2f)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_6656 : ∀ i, 6656 ≤ i → i < 6912 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 6656) (count := 256) (packed := 0x1c0f0180702c0801c3b03c0706c1801c6b02c0712c0401c0b08c0703c1b01c0a05c070300b01c0a0bc0702c0c01c17030070081a01c0f02c0709c7b01c0b03c070184b01c2f41c074bc0b01d1306c0702c2701c040080705c0f01c0202c070100401c0b080071dc5301c0f21c0706c0b01c5f03c0702c1401c14028070481b01c1702c0703c0401c0b020070280f01c140fc0733c0b01c0408c0702c1701c0f020070080a01c0c02c0705c0601c0b06c070381401ccb0100703c0b01c570ec0702c0f01c2405c0709c8f01c0202c0706ca701c0b0bc071ac2301c0203c070fc0b01c3b0500702c5f01d070080703c1701c2f02c070680f01c0b1dc0705c0c01c1b14c072cc0b01c0f0100702d2b01c2703c0721ccf01cc302c070180601c0b1ec0703c1201c1709c0712c0b01c230780702c0801c530200729c0601c0f02c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_6912 : ∀ i, 6912 ≤ i → i < 7168 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 6912) (count := 256) (packed := 0x2c070ec0a01c0b06c0729c0801c5303c0736c0b01c2705c0702c2301cd74ac0703c2c01c1702c0706c0f01c0b09c0708cff01c9f038070200b01c0f0400702c1701c0403c070586b01c7b02c0705c5701c0b0580703c0c01c1b08c0709c0b01c0a0c80702c2f01c0605c0724c4b01c0f02c070782701c0b03c0732c0a01c081dc070bc0b01c0e2cc0702c0201c0a008070080f01c1402c070881b01c0b0080705c1e01c0f0400714c0b01c2803c0702c8701c0445c070283b01c1b02c0703c1401c0b050070180f01c1706c070280b01c0e33c0702c0201c0f08c070ec0401c1202c070281701c0b0fc0706c0801c2315c0703c0b01cb312c0702c0f01c1a23c0717c2701c1602c070381e01c0b05c070182f01c0c03c070d00b01c170100702c1c01c060ec0703cd701c1602c0708c0f01c0b38c070fc1701c08010070480b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_7168 : ∀ i, 7168 ≤ i → i < 7424 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 7168) (count := 256) (packed := 0x200b01c0e1dc0702c2701c0f05c0733c2201c1b02c0715c1001c0b08c070111301c1406c0703c0b01c0423c0702c0f01c23070070201701c2702c071ac0601c0b36c0705c3b01c0203c0727c0b01c7709c0702c1b01c0e0fc0703c2301c3002c070280f01c0b020070bc0a01c170380708c0b01c0f0380702cb301d3b03c0709c5301c8f02c070601701c0b0300703ccf01d2f0b00705c0b01c9308c0702c1201c870bc0706c5f01c0f02c070109f01c0b03c0714c1b01c57050070200b01c171ac0702c1401c270080744c0f01c2802c073fc0401c0b35c070601701c0f09c0717c0b01c1403c0702c0801c0e15c0708c7b01c4b02c0703c2f01c0b078070600f01c6b05c0706c0b01c0a0400702c1401c0f020070bc1b01c3f02c070103b01c0b12c070282701c1c0100703c0b01c230280702c0f01c1b30c0705ccb01c26)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_7424 : ∀ i, 7424 ≤ i → i < 7680 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 7424) (count := 256) (packed := 0x1c0802c0732c1e01c0b008070101b01c0f24c0709c0b01c0603c0702c2301c04058070200401c5302c0703c1701c0b41c0708c0f01cff12c0705c0b01c0606c0702c0c01c0f028070e85701c0802c070bc0e01c0b05c070292f01c2708c0703c0b01c1738c0702c0f01c182cc070081b01c2302c070500a01c0b0080745c1701c0203c070700b01c3f0bc0702c5301c1b0080703c2201c0c02c070180f01c0b06c0709c0201c2f05c070300b01c0f0fc0702c0201c1703c0723c2701c1202c0706c4b01c0b27c0703c0a01c0a060070ec0b01d073fc0702c0201cb308c0705c2f01c0f02c0721c2201c0b03c070180201c1b010070980b01cdb05c0702c0201c7b06c070200f01c1702c0735cc301c0b008070100a01c0f0ec070500b01c4b03c0702c1701c1014c074ad1701c1602c0703c1b01c0b0bc071080f01c3b02807)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_7680 : ∀ i, 7680 ≤ i → i < 7936 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 7680) (count := 256) (packed := 0x14c070280b01c1709c0702ccf01c060280715c0a01c0f02c0706c2f01c0b03c070181701ca71ac0741c0b01c040280702c1401c2335c0709c0f01d2b02c070189301c0b028070505701c0f05c070480b01c0403c0702c0a01c1706c070ec2301c0a02c0703c5f01c0b050070fc0f01c200bc0708c0b01c7b0380702c2001c0f0480705c8701c0202c0738c1b01c0b050070503f01c1409c0703c0b01c0e05c0702c0f01c040ec070082401c1702c074ec0601c0b028070f00a01cd703c0712c0b01c0e1ec0702c1701c3b1dc0703c0e01c3202c0705c0f01c0b0200706c2301c3f30c070bc0b01c0f15c0702c1b01c8f03c0708ca701c9302c070280601c0b0980703c0a01c140fc070700b01c1b0680702c3b01c7717c070281701c0f02c070100601c0b03c0705cdb01c87088071ac0b01c2314c0702c0a01c2f0280706c0f)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_7936 : ∀ i, 7936 ≤ i → i < 8192 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 7936) (count := 256) (packed := 0x3c2f01c1b02c070180f01c0b14c0715c1201c2706c070080b01c0f0380702c2301ce303c0705c5a01c0202c0729c1001c0b0ec0703c0201c0c1ec0730c0b01c5305c0702c1b01cdb030070300401c0f02c070281801c0b03c0709c0c01c4b08c070200b01c1b4ec0702c1701c1824c070c00f01c2302c0705c0e01c0b0080717c0201c0f0100744c0b01c1003c0702c0801c9f05c0706c0401c7702c0703c2301c0b4bc070780f01c02038070480b01c570500702cc301c0f09c071101701cb302c070ed0701c0b21c0705c8f01c1436c0703c0b01c2206c0702c0f01c0408c071ac2401c0802c0709c3f01c0b020070501e01c1703c0706c0b01c0a29c0702c2701c100bc0703c1b01ccb02c070180f01c0b028070104b01c0c0680705c0b01c0f0380702c0c01c1b03c070207701c2702c0708c0a01c0b05c0703ce301c16)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_8192 : ∀ i, 8192 ≤ i → i < 8448 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 8192) (count := 256) (packed := 0x1c020280703c0b01c040180702c0f01cc321c070080e01cd702c0705c2401c0b08c070385f01c0a03c0745c0b01c2806c0702c0c01c2305c0703c1001cff02c0724c0f01c0b030071ec0c01c5309c0706c0b01c0f0b80702c3f01c2f03c0717c1701c1c02c070100401c0b0200703c0801c0c0100708c0b01c100380702c0201c1b098070500401c0f02c074ac1401c0b03c071ac2701c170ec070200b01c2208c0702c0201c3f0580727c0f01c5702c0706c1701c0b12c0721c0c01c0f0280705c0b01c2703c0702c0c01d470fc0732c0401c2602c0703d1701c0b05c070180f01c1b15c0714c0b01c170bc0702c0a01c0f06c0708c0601c1402c071dc0601c0b23c070681701c2f33c0703c0b01c5f0100702c0f01c061ac070fd1301c1602c070881b01c0b080070ec0201c7b03c070300b01c230900702c0801c1702807)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_8448 : ∀ i, 8448 ≤ i → i < 8704 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 8448) (count := 256) (packed := 0x980721c1701c0202c0703c7b01c0b45c0705c0f01c3f32c070480b01c1036c0702c2301c0f0bc0712c2701c1402c074bc0401c0b2cc0708c7701c170fc0703c0b01c2f0a00702c0f01c3b06c070580601c0802c070101701c0b44c07060c301c0203c0705c0b01c0a0100702ce301c9309c0703d4701c2302c070380f01c0b05c071dc1401c8f068070fc0b01c0f0100702c3b01ccb03c070bd3b01c1b02c0709c2301c0b0a00703c1701c5706c070080b01c4b17c0702c2701c10020070f05301c0f02c07028cf01c0b03c0706c1601c1c05c070780b01c060680702c1b01c1708c070200f01c2702c070292f01c0b1ec0714c1401c0f0400738c0b01c1b03c0702c0201d130300705c2801c6b02c0703d2b01c0b1dc070180f01c08018070980b01c3b05c0702c2f01c0f0080706c2201c1702c0708c8f01c0b0480712c1b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_8704 : ∀ i, 8704 ≤ i → i < 8960 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 8704) (count := 256) (packed := 0x100201ccf06c0705c0b01c0e0bc0702c0801d4f27c070980f01c7b02c0717c3b01c0b05c0706cb301c0f018070080b01c1703c0702c1b01c23028070305701c0a02c0703c0e01c0b020070180f01c0a0500712c0b01c1b0180702c1c01c0f078070482301c5302c070281a01c0b008070281e01c1605c0703c0b01c271ac0702c0f01c1733c0706c0401c0202c070181401c0b09c072cc1b01c0803c0724c0b01d1708c0702c0c01c570080703d0701c3b02c070880f01c0b0bc0723c1601c6b0100709c0b01c0f05c0702c5301c5f03c070300401c1702c0727c2701c0b15c0703c2301c770100706c0b01c060500702c1701c100080708c1b01c0f02c0705c0401c0b03c0735c3f01c2712c070280b01c140100702ca701c1b05c070ec0f01c0c02c0730c1401c0b06c070bc1201c0f010070780b01c2303c0702c9f01c2c)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_8960 : ∀ i, 8960 ≤ i → i < 9216 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 8960) (count := 256) (packed := 0x1c1e03c0715cc301d3b02c070282201c0b0080703c9301c1405c070500b01ccb06c0702c2301c1709c0738c9f01c0f02c070a00e01c0b03c0708c5701c3b14c0706c0b01cff0400702c2f01c140080705c0f01c0a02c0709c0a01c0b028070381201c0f08c070bc0b01c7703c0702c2701c1b17c071ec3f01c1702c0703c2201c0b06c070280f01cb30400721c0b01c1851c0702c1701c0f23c070801001c2702c0705c2301c0b008070ec4b01c5f0a00703c0b01cd709c0702c0f01c2f05c070087b01c3f02c070880e01c0b4ec070501e01c1b03c070080b01c0e15c0702c8701c1806c0703c1701c3002c070180f01c0b0ec0705c2f01c230a0070580b01c0f0680702cdb01c4b03c0714c0e01c1202c070bc1b01c0b0080703ccb01c1729c070280b01c0424c0702c0801c27048070080a01c0f02c0708c1701c0b03c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_9216 : ∀ i, 9216 ≤ i → i < 9472 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 9216) (count := 256) (packed := 0x33c0715c2701c0203c070500b01c2205c0702c3b01c0444c0703c0601c1702c0753c0f01c0b08c070188701c1b088070080b01c0f0400702c1701c2303c070592f01c1602c0705cff01c0b09c0703c0c01c2017c070700b01ca70fc0702c0201c0605c0735c2301c0f02c070681b01c0b03c070192b01c1e0100708c0b01c530ec0702c7701c060bc070280f01c1b02c070402701c0b0080705c1401c0f06c070200b01c2f03c0702c6b01c0a36c070300e01c0a02c0703c0a01c0b0300706c0f01c17040070700b01c140180702c1b01c0f030070284b01c1202c070281701c0b32c070282301c0a0180703c0b01c1b0600702c0f01c0e0500708c1401c0802c0733c5f01c0b05c0709c0a01c3003c070ec0b01c170100702c0c01c3f1ec0703c2701c0a02c0723c0f01c0b008074ac1701c4b0bc070480b01c0f0180702c0c)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_9472 : ∀ i, 9472 ≤ i → i < 9728 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 9472) (count := 256) (packed := 0x2c1c01c0f05c070087701c0202c0709c1001c0b0200706c2f01c870900703c0b01c1e0180702c0f01c04070070281701c3b02c070bc5701c0b0700705c3f01d2b03c070200b01c1b0600702c0801d170300703cdb01c2702c070280f01c0b0300729c1201c1708c070200b01c0f09c0702c9301c0a03c0706c3b01c2302c070181701c0b0280703c1b01c2f0380705c0b01c041ec0702d0701c1a0080709c0401c0f02c070b02301c0b03c070394701c140fc070a80b01c1706c0702c0a01ccf030074bc0f01c0202c070500401c0b0480712c1701c0f15c0706c0b01c0a03c0702c5f01c2708c073fc1b01c0802c0703c5301c0b050070380f01c2305c070fc0b01ce323c0702c1201c0f030070700a01c0202c0721c1801c0b06c0717cd701c9f1ac0703c0b01c930100702c0f01c7729c0705c1001c2f02c0706c0601c0b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_9728 : ∀ i, 9728 ≤ i → i < 9984 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 9728) (count := 256) (packed := 0x1c0b09c070283b01c0f1ec070080b01c9f03c0702c4b01d5b058070bc0a01c0a02c0703c1701c0b08c070ec0f01d4f23c0705c0b01c060500702c2601c0f048070501b01c9302c070182701c0b05c071ac0c01c300bc0703c0b01c170880702c0f01c1b14c070482301ca702c070fc0a01c0b06c0730c1701c2703c0708c0b01c0e0100702c2601c8f4bc0703c0401d0702c0706c0f01c0b0280738c0201c5705c071ec0b01c0f08c0702c2f01c1703c070308701c7702c070400401c0b0300703c5f01c1b4ac070bc0b01c0a35c0702c0c01c0e06c0705c2701c0f02c070383b01c0b03c070502301ccb3fc070780b01c3c05c0702c0801c060800708c0f01c1702c070ec1b01c0b0fc0736c1601c0f028070780b01c6b03c0702c1701c2f09c0751c2801c1b02c0703c4b01c0b0080714c0f01c1206c0727c0b01c232cc07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_9984 : ∀ i, 9984 ≤ i → i < 10240 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 9984) (count := 256) (packed := 0xec0702c3f01c100200714ca701c0f02c0712c0601c0b03c071ec1701c1b038070200b01c3b09c0702c2301c5f06c070300f01ce302c070401001c0b0bc0708c4b01c0f05c070780b01cc303c0702cff01c170080709c0e01c2f02c0703c1b01c0b020070100f01c0a08c070700b01d3b14c0702c2801c0f0fc0705cd701c1b02c070381e01c0b1ac070289f01c2006c0703c0b01c2405c0702c0f01c2753c070505f01c1702c070502301c0b0300706c1c01cdb03c070080b01c1a33c0702c1701c0e30c0703c0401c6b02c0705c0f01c0b15c070600c01c0a0ec0717c0b01c0f0100702c1201c1003c070203f01c2002c070600601c0b21c0703c2701c230500735c0b01c2f0100702c5301d2f0200706c1701c0f02c071dc0e01c0b03c0705c1b01c080180712c0b01c2741c0702cb301c144ec070200f01c3f02c0708c2f)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_10240 : ∀ i, 10240 ≤ i → i < 10496 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 10240) (count := 256) (packed := 0x8c0f01c0b0300706c1e01c5f0180756c0b01c0f29c0702c1b01c1e03c0705c2801c0802c070113b01c0b08c0703c5701c27018070fc0b01c1b05c0702c0a01c2321c072cc0e01c0f02c070400e01c0b03c070107701c120100736c0b01c1a0180702c1701c060ec0706c0f01c2602c0705c0401c0b0280709c1b01c0f14c0708c0b01c0403c0702c2001c3b05c070202701c0202c0703cc301c0b23c071dc0f01c9327c070c00b01c3f06c0702c0801c0f058070581701c0202c0717c0e01c0b1ec0705c1601c4b0880703c0b01c320bc0702c0f01c1009c070301b01c1e02c07088db01c0b38c0721c2301c1703c073fc0b01c8f12c0702c0a01c1b24c0703c6b01c0202c0709c0f01c0b06c070100c01c1e44c0705c0b01c0f0100702c2701c0403c0741c2f01c2002c0706c1a01c0b05c0703c0201c080280715c0b01c17)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_10496 : ∀ i, 10496 ≤ i → i < 10752 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 10496) (count := 256) (packed := 0x1c2306c0702c0f01c040bc0709c0a01c0a02c0705c0401c0b24c0751ca701c8f03c0706c0b01c2f4ac0702c2301c6b05c0703c1b01cb302c0732c0f01c0b0fc0708c0c01c12010070080b01c0f0180702d1301c1b03c0727c1701c2a02c0735c2f01c0b06c0703c1401c0a08c070280b01c180180702d5b01d07020070bce301c0f02c0706c8701c0b03c070fc2001c17040070200b01c570180702c0c01c1e050074ec0f01c1c02c070181701c0b030070402701c0f0bc0705c0b01c5303c0702c2001c0406c070580601c1202c0703c8f01c0b05c070180f01c12040070080b01c170600702d4701c0f08c070500601c3b02c071ac1b01c0b09c0744c1701c230100703c0b01c180280702c0f01c1017c07020b301c1b02c070607b01c0b12c070185301c0c03c0709c0b01c870180702c0801c1732c0703c3b01d1702c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_10752 : ∀ i, 10752 ≤ i → i < 11008 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 10752) (count := 256) (packed := 0x2c0703c0601c0b0200705c0f01c1b038070ec0b01c0a38c0702c0a01c0f06c071183f01c0a02c072cc5701c0b08c0709cdb01c1712c0703c0b01d131dc0702c0f01c23058071ec2701d4f02c070501701c0b0500723cff01c0a03c0705c0b01d2f0400702c6b01c040300703c2301c1b02c0745c0f01c0b05c0717c0201c3b06c0708c0b01c0f0e00702c1401ca703c0712c7b01c5702c070780401c0b0bc0703c1701ce3018071ac0b01c0a08c0702c1b01c10008070200e01c0f02c0709c4b01c0b03c070103b01c5305c070200b01c1b27c0702c2701c17058070280f01c0202c070fc0601c0b030070ec2301c0f17c070300b01ccf03c0702ccb01c930080705c0401c2702c0703c3f01c0b050070bc0f01c2a41c070280b01c4b05c0702d1701c0f048070280e01c1702c070185301c0b0ec0715c1601c1e0500703c0b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_11008 : ∀ i, 11008 ≤ i → i < 11264 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 11008) (count := 256) (packed := 0x5c0b01c230fc0702c1b01c27048070280f01c0a02c070286b01c0b05c070185f01c0f09c070080b01c1703c0702c2301c4b23c070780a01d4702c0703c1401c0b0780708c0f01c16010070bc0b01c0659c0702c3b01c0f45c0706c0601c0802c070180601c0b080070101b01c1205c0703c0b01c0424c0702c0f01c17048070480e01c2302c0727c0a01c0b008070380201c5703c0729c0b01c2706c0702c7701c2f14c0703c0601c0c02c070180f01c0b09c0733c0c01c0253c0706c0b01c0f05c0702c1401c3f03c070201b01c1702c070381401c0b0500703c2f01c0c1ac0709c0b01c3b0400702c1701c1b08c070280401c0f02c0705c2701c0b03c070381c01c2351c0730c0b01c5f0100702c8701c1405c070800f01c0202c0706c1401c0b020070282a01c0f0880724c0b01d6703c0702ccf01c0e028070fc1701ccb)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_11264 : ∀ i, 11264 ≤ i → i < 11520 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 11264) (count := 256) (packed := 0x1c0202c0708c2801c0b0200703d1301c1c05c0706c0b01c7b0400702c0201c17028070481b01c0f02c070280601c0b03c070bc0801c3f29c0717c0b01c060380702c0201c1b09c0705c0f01c0202c070181001c0b06c0753c8701c0f0fc070480b01d0703c0702c8f01c180bc071dc2301c1702c0703cd701c0b0c0070100f01c080380708c0b01c2f12c0702c1701c0f1ac070081401c1402c0705c1401c0b030070189301c1b0780703c0b01d6b08c0702c0f01c0405c0744c3b01c2702c0723c2f01c0b15c070100801c0a03c070300b01c6b09c0702c1601cc30800703c1701c5302c0712c0f01c0b2cc0705c2301c0833c070200b01c0f3fc0702c0c01c8703c0708c1001c1b02c070401001c0b0500703c4b01c1706c070300b01c3f0100702c0201c0a0ec071883801c0f02c0715c1701c0b03c0706c1201c0801007)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_11520 : ∀ i, 11520 ≤ i → i < 11776 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 11520) (count := 256) (packed := 0x3c070200b01c2305c0702c2601c0406c0703c1a01c1702c070bc0f01c0b0200745c2701c0235c070700b01c0f0400702c1701c0e03c0736c0601c0202c0705c1b01c0b1ac0703c3b01c8732c070200b01c270bc0702c0801c0e05c07028ff01c0f02c070195b01c0b03c070ec1401c2f06c071ec0b01c930b80702c0201c18078070300f01c2302c070181001c0b17c0705c0801c0f0280709c0b01c0403c0702c1b01c0a0200729c2f01cd702c0703c2301c0b0ec0727c0f01c1714c070700b01c1b15c0702d4f01c0f4ac070211701c7702c070101701c0b05007028b301c270500703c0b01c060280702c0f01c5308c0706c0401c8f02c070380a01c0b05c070fc1b01c2303c074ec0b01c170f00702c1c01ce30300703c9f01c2f02c070180f01c0b0700709c1701c0a0100715c0b01c0f06c0702c0801c0a03c0756c27)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_11776 : ∀ i, 11776 ≤ i → i < 12032 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 11776) (count := 256) (packed := 0xbc0e01c1402c0708c9f01c0b1dc07010cb01c0c0280703c0b01c1b0380702c0f01c8f0fc0712c1701c0202c0709c5301c0b08c0705c7b01c6b03c070080b01c100ec0702c2701c2329c0703c0e01c3402c070280f01c0b0480735c1b01c170600714c0b01c0f36c0702c0201c0603c070fc2301c2702c070281701c0b0480703c0201cc30100705c0b01c5706c0702c2f01c0a070074ac3f01c0f02c070181a01c0b03c0724c0a01c5f0600706c0b01c1708c0702c0201c040480709c0f01c0802c070100401c0b14c070101701c0f2cc070ec0b01c0403c0702c0201c1b12c070208701c3f02c0703c7701c0b06c070280f01d2f05c0741c0b01c5330c0702c9301c0f0a00708c0e01c0c02c0706c0401c0b008070101c01c0809c0703c0b01c0e0880702c0f01c040580705c3201c0c02c071dc0401c0b0300712c2f01c1b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_12032 : ∀ i, 12032 ≤ i → i < 12288 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 12032) (count := 256) (packed := 0x1c0f5ac0706c0b01c2303c0702cdb01c0a59c070081b01c1202c0703c1701c0b09c070600f01c020680705c0b01c0a0180702c2301c0f058070083b01c2f02c070282e01c0b05c0708c0a01d0717c0703c0b01c170100702c0f01c2e56c070ec0601cff02c0706c2701c0b0080714c1701d4703c0744c0b01c240fc0702c4b01c060080703c0601c2302c070500f01c0b1ec070bc0801c1b05c070280b01c0f0900702c0c01c1703c070080601c1602c071ac2301c0b0200703d2f01c1215c070700b01c0e1d00702c1e01c3b0bc0705cc301c0f02c070101b01c0b03c0709c2001c120100727c0b01c2f05c0702c3f01d6708c070200f01c1702c070385f01c0b3fc070101401c0f06c070300b01c0603c0702c1701c18020070092b01cdb02c0703c2f01c0b21c0706c0f01ccf24c072cc0b01d5b1ac0702c1b01c0f05c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_12288 : ∀ i, 12288 ≤ i → i < 12544 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 12288) (count := 256) (packed := 0x6c070080e01c0f02c0708c0401c0b03c070181701c080380732c0b01c8712c0702c6b01c2f020070280f01c2702c074ec1b01c0b08c070fc9f01c0f05c071dc0b01c1803c0702c5301c1724c070480401c1b02c0703c0601c0b29c070180f01d6b06c071ac0b01c5f0400702c0a01c0f21c0705c2301c1402c070bd1701c0b0080706c0201c570180703c0b01c8f05c0702c0f01c0e020070480e01c1702c071ec3b01c0b30c070404b01c3f03c070200b01c1b08c0702c1701c2715c0703c0e01ca702c0705c0f01c0b028070381601c2f09c070200b01c0f0100702c5f01c0603c0706c0e01d2b02c0733c7b01c0b0080703c1b01c0c38c070300b01c9f0280702c1401c4b0080708c1701c0f02c070180401c0b03c0705c2701c77028070fc0b01cb306c0702c1c01c6b030070780f01c3b02c070681001c0b048074bc8f)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_12544 : ∀ i, 12544 ≤ i → i < 12800 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 12544) (count := 256) (packed := 0x30c0a01c0a0b00709c0b01c0f17c0702c1401c0403c0705c5701c3f02c0724c2701c0b0980703c1401c02060070200b01c0405c0702c2301c060080706d0701c0f02c070182f01c0b03c0708c1b01c2727c070ec0b01c061dc0702c1701c0e028070bc0f01c1602c0705c8f01c0b03007028d701c0f08c070500b01c0403c0702c0201c5705c0714c1801c2302c0703ce301c0b0200709c0f01c020bc0706c0b01c770280702cb301c0f028070701701c1c02c070282301c0b15c0705c5f01c3b0680703c0b01c040100702c0f01c1b0200759c4b01c0a02c07010cb01c0b06c0741d4f01c1703c070200b01c0a14c0702c2f01d1308c0703c0601c7b02c0706c0f01c0b4bc073fc3b01c230600705c0b01c0f0280702c0a01c0403c0738c1801c5302c0709c0e01c0b05c0703c0801c1b038070080b01c170100702c2701c06)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_12800 : ∀ i, 12800 ≤ i → i < 13056 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 12800) (count := 256) (packed := 0x1c140080727c1b01c0802c0705d2f01c0b0500736c5701c1c03c070080b01c0435c0702c3f01c1b05c0703c2f01c0a02c0744c0f01c0b06c075ac1201c12010070280b01c0f0500702c0201c2303c070501701c2602c0706c0401c0b0780703c5301d3b0280733c0b01cff29c0702c0a01c2712c070282301c0f02c070412b01c0b03c070680801c1709c0708c0b01c6b0100702c3b01c0606c070480f01c2f02c070181701c0b24c070180a01c0f0100705c0b01ce303c0702c7701c181ec070a81401c0202c0703c1b01c0b05c0712c0f01ca70100717c0b01c171000702c1401c0f028070fccf01c1b02c070501e01c0b45c070bc1701c8f06c0703c0b01c270ec0702c0f01cb33fc0708c3f01c0802c070606b01c0b09c0706d6b01ccb03c0715c0b01c3b4ec0702c1b01c170bc0703d6701c1202c074ac0f01c0b00807)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_13056 : ∀ i, 13056 ≤ i → i < 13312 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 13056) (count := 256) (packed := 0x1ac0705c0f01c270fc070080b01c230280702c2f01c0f008070093b01c9f02c070501b01c0b020070391701c170500703c0b01c041ec0702c0f01c0a020070207701c1b02c070ec1701c0b56c0708c0201c0203c0705c0b01d7f0100702c1201c0e0300703c2701c0802c070180f01c0b05c0706ca701c0a08c0724c0b01c0f27c0702c1b01c2f03c071dcb301c2302c074bc1401c0b0c80703c1701c0a12c0714c0b01c1b33c0702c0a01d4709c070480601c0f02c0717c2301c0b03c070382f01c0a05c070580b01c3f0180702c1201c1741c0706c0f01c2002c0709c0a01c0b0280732c1b01c0f0400721c0b01c0403c0702c2701c0408c0705c3b01c0202c0703c2401c0b14c071ac0f01c23090070c80b01cc305c0702c7b01c0f1dc070ec0601c1702c070104b01c0b17c0723c1201c2f0d80703c0b01c5309c0702c0f)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_13312 : ∀ i, 13312 ≤ i → i < 13568 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 13312) (count := 256) (packed := 0x2c8f01cd744c070280f01c0802c0708c5701c0b05c070bc1201c0f0ec070300b01c1703c0702d0701c2732c0706c1401c2802c0703c0e01c0b08c070100f01c3b09c071ec0b01c040400702c2601c0f0bc070214701c1602c0723c5f01c0b0fc07088cf01c0205c0703c0b01c2f06c0702c0f01c17050070502301c5702c070880401c0b058070102701c0c03c0706c0b01c100500702c9f01c4b0080703c1b01c0802c070100f01c0b5fc070ec0201d1315c070200b01c0f05c0702c0201c1b03c070bc0a01c1702c0741c3601c0b06c0703c3f01c0a038070280b01c0a0500702c1701ca70580730c1a01c0f02c0705c0401c0b03c070182301cdb0bc0709c0b01c0a24c0702c0a01c0605c0708c0f01c0802c070402701c0b0200715c0801c0f0380712c0b01c7b03c0702c0801c8706c070281701c0a02c0703c1e01c0b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_13568 : ∀ i, 13568 ≤ i → i < 13824 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 13568) (count := 256) (packed := 0x1c0b0580703c7b01c0c05c075fc0b01c230100702c3b01c17048070fc2701c0f02c070602e01c0b03c070606b01c14038070200b01c1a0bc0702c2301c060200705c0f01c2002c0706c1401c0b4ec0708c0c01c0f028070080b01c0e03c0702c0c01c0609c070584b01c1702c0703cb301c0b0200717c0f01c1b08c070080b01c0e0ec0702c1701c0f06c070c02f01c2302c0705c0601c0b38c074ac1e01c7b45c0703c0b01c3b0900702c0f01c1a05c070080401c0802c0714c1b01c0b35c070380a01c4b03c0751c0b01c0621c0702c1201c240580703c1701c1b02c072cc0f01c0b0bc0705c0201c1c06c0729c0b01c0f09c0702c1601d8303c070514f01c2f02c070fc7701c0b0580703c1401c173fc070ec0b01c100400702c1b01c1a14c0709c0601c0f02c070101701c0b03c070409301c6b30c0705c0b01c1b07807)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_13824 : ∀ i, 13824 ≤ i → i < 14080 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 13824) (count := 256) (packed := 0x5c0702c0801c1012c0703c5701c1702c0708c0f01c0b21c070285f01c080bc071ac0b01c0f0fc0702c1701c5303c07020e301c1b02c0705c0401c0b08c0703c2701c0806c070480b01cdb0500702c9301c2305c0717d8301c0f02c070197f01c0b03c0706c1401c0a010070300b01c2751c0702c1b01c57008070500f01c4602c070291301c0b09c0705c7701c0f29c0708c0b01c1b03c0702c3f01d4f070070ed2f01c2002c0703c0a01c0b15c070380f01c170100709c0b01c1008c0702c4401c0f0080706c9f01d3b02c070381701c0b36c071dc1b01c080380703c0b01ccf0600702c0f01c2f0ec070780401c4b02c0735d6701c0b05c071ec2301c2703c070580b01c1706c0702cc301c3b0fc0703c8701c0202c0715c0f01c0b12c070101701c0a0600706c0b01c0f14c0702ccb01d1703c070781b01c0202c070bc04)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_14080 : ∀ i, 14080 ≤ i → i < 14336 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 14080) (count := 256) (packed := 0x381001c0b0bc0721c3b01c0c0780703c0b01c230100702c0f01c1a09c0706c1701c2f02c070680e01c0b0980705c1b01c1203c0717c0b01c5356c0702c2301c060080703c0a01c0202c0709c0f01c0b0580708cb301c171ac071dc0b01c0f06c0702c2701cc303c0745c0401d1302c071ec1701c0b0ec0703cdb01c9f08c0705c0b01c100100702c0201c2c0280712c1b01c0f02c07018a701c0b03c0733c5301cd723c0760c0b01c1709c0702c0801c1b0bc0741c0f01c0c02c070182301c0b06c072cc1701c0f028070fc0b01c2f03c0702c0a01c100580709c0601c1202c0703c3b01c0b050070180f01d2b05c070480b01c0432c0702c1401c0f08c0729c0601c8702c070ec2f01c0b53c070401c01c1b0100703c0b01c4b0400702c0f01c2706c0705c0601c1402c075ac1401c0b0300724c0201c7703c070280b01c3f)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_14336 : ∀ i, 14336 ≤ i → i < 14592 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 14336) (count := 256) (packed := 0x1c1403c0702c5701c1b1ac070201801c0202c0703c1701c0b06c070100f01c0a36c0705c0b01c271000702c0201c0f020070087b01c2a02c0706c0401c0b05c070102f01c532cc0703c0b01c1745c0702c0f01c23028070080401ccf02c070bc3f01c0b048070381701c1b03c0709c0b01c571dc0702c0a01cff06c0703c2301c1e02c070280f01c0b17c070894701c0805c0708c0b01c0f0bc0702c2001c1703c070300401c1602c0753c1b01c0b0080703cc301c270180712c0b01c7708c0702c1401c5f0d00705c0e01c0f02c070386b01c0b03c070788f01c0206c0714c0b01c0a05c0702c4b01d8b4bc070580f01c1702c070289f01c0b0200706c2301c0f44c070280b01ca703c0702c1701c100200708c2701c1402c0703c1801c0b078070fc0f01c14010070280b01c1b0b00702c1601c0f05c0732c5f01c0c02c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_14592 : ∀ i, 14592 ≤ i → i < 14848 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 14592) (count := 256) (packed := 0x2c0709c1b01c0b03c070181701cc3040070200b01c230380702c2701c3f14c070ec0f01c1b02c070282f01c0b008070415b01c0f05c070080b01d8f03c0702c2301c170fc070bc2401c2702c0703c0401c0b0080706c0f01c4b0100723c0b01c1409c0702c1b01c0f0ec0705c0601c5702c070282201c0b02007060ff01c9308c0703c0b01c1b05c0702c0f01c3b1ec0709c0601c1702c070c8cf01c0b07007018e301c5f03c072cc0b01c9f0180702c1701c0e4ec0703c3f01c0802c0705c0f01c0b020071ac1b01c12038070200b01c0f0100702c2f01c2703c070480601d1702c0712c8701c0b0580703c1e01c0c09c070bc0b01c1406c0702c3c01ccb08c0751c1701c0f02c0756cd701c0b03c0705c4b01c230100706c0b01c180280702c1e01c18028071ec0f01c0202c0738c1401c0b62c070102701c0f0d8074ac0b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_14848 : ∀ i, 14848 ≤ i → i < 15104 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 14848) (count := 256) (packed := 0xfc0b01c0f1ec0702c0a01c0603c0705c2f01c0c02c0708c1e01c0b0480703c1b01c0a0500709c0b01d1305c0702c8701c14048070d06b01c0f02c070602701c0b03c07090cb01c0217c070480b01d2b06c0702c1701c2333c070300f01c5302c0705c3b01c0b0bc070181401c0f0780706c0b01c3f03c0702c0201c0405c0736c1b01c2f02c0703c2e01c0b008070280f01c8f0380708c0b01cb30fc0702c0201c0f15c071dc1701c1402c0724c0e01c0b06c0705d6701d4f35c0703c0b01c0408c0702c0f01ce3020070082701c0a02c0706c0401c0b048070bc0a01c1703c070080b01c040a00702c7b01c0e0280703c0401c3b02c0714c0f01c0b1ac070502301c1b0880705c0b01c0f0280702c3f01c1e03c0708c0e01ca702c073fc0a01c0b05c0703c9f01c0821c070280b01c170280702d2f01c241dc070583b01c0f)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_15104 : ∀ i, 15104 ≤ i → i < 15360 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 15104) (count := 256) (packed := 0x1c2702c0705c0601c0b06c070401c01c0803c070bc0b01c2309c0702cb301c8705c0703c9301cdb02c0706c0f01c0b30c070500a01d6714c070200b01c0f4bc0702c2301c0603c0709c1701c1402c070284b01c0b0a00703c1e01c1b0ec0738c0b01c5f0180702cd701c2f06c070a08f01c0f02c070281801c0b03c070183f01c1708c070080b01ccb0280702c1201c27020070080f01c2302c070681701c0b15c070b82f01c0f09c0705c0b01c4b03c0702c0a01c0602007050a701c1b02c0703c2301c0b05c0723c0f01c3f06c070580b01c174ac0702c5f01c0f12c075ac0a01c0802c070693b01c0b0580706c1701c6b0fc0703c0b01c7b0bc0702c0f01d5b08c0714d7f01c7702c0715c1a01c0b0200717c1e01c2303c0721c0b01c1b3fc0702c0801c1753c0703c0a01c1e02c070280f01c0b09c0712d0701c0c27c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_15360 : ∀ i, 15360 ≤ i → i < 15616 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 15360) (count := 256) (packed := 0x50070480b01c0617c0702c2601c0f2cc070080401c1b02c0708c0a01c0b098070180201c1706c0703c0b01c0627c0702c0f01c040bc070481001c3f02c070181701c0b08c0706c0801c0a03c0705c0b01c2f24c0702c1b01c235ac0703c0a01c0c02c0721c0f01c0b05c0709c0c01c7b010070300b01c0f0600702c4b01cb303c070502301c0802c070902f01c0b41c0703c1701c0859c0708c0b01cd715c0702c1201c6b23c0706c0601c0f02c070fc0401c0b03c070781b01c0a05c070c00b01d2f08c0702d4701c1709c070080f01c3a02c0733c3f01c0b008070185301c0f0bc070800b01c3b03c0702c0a01c240080705c2e01cc302c0703c4a01c0b050070180f01c0812c0706c0b01c0605c0702c2701c0f0200708c1b01c1702c070187701c0b078070386b01ca70600703c0b01d070100702c0f01c1b45c0760c57)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_15616 : ∀ i, 15616 ≤ i → i < 15872 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 15616) (count := 256) (packed := 0x6c0f01c1202c070ec1001c0b05c070381b01c0f1ac0759c0b01c1703c0702d5b01c5f0700724c0401c8f02c0703c0401c0b1ec070280f01c2f040071600b01c0e06c0702c2301c0f0080735c1e01c0202c070e00401c0b0200708c0c01c0205c0703c0b01c570180702c0f01c1762c072cc1b01c3b02c0712c1a01c0b0f0070109301c5303c0741c0b01c0e0180702c0201c1b0480703c5f01c2302c070100f01c0b06c070282701c8738c070280b01c0f05c0702c3201d6b03c070a03b01c1702c0706c2301c0b0bc0703ca701c120500717c0b01c270180702c1701c04020070ec4a01c0f02c0705c5301c0b03c071dc0a01c1b0380756c0b01c1021c0702c0801c4b05c070fc0f01c9f02c0736ccb01c0b33c070107b01c0f4ec0709c0b01c1a03c0702d2b01c140ec070501701c0202c0703c1b01c0b0280705c0f01c14)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_15872 : ∀ i, 15872 ≤ i → i < 16128 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 15872) (count := 256) (packed := 0x1c3b05c0729c0b01c6b0100702d3b01c17028070a80e01c0f02c0706c1401c0b03c0709c0201c020fc070080b01c040280702d6b01c0e4ac0705c0f01c1e02c071ece301c0b08c070683b01c0f0100733c0b01c9303c0702c2f01c2306c0723c0e01c1702c0703c0a01c0b020070ec0f01c44038070bc0b01c1444c0702c1701c0f09c070702301cff02c0705c1b01c0b030070280201c0c15c0703c0b01cc30380702c0f01d8f05c070300401c1b02c0709c1e01c0b0ec070100801c1403c070700b01c0e08c0702c2701c2f0080703c1701d4f02c070500f01c0b0080705c0801c0a51c070080b01c0f0400702c1b01d2b03c070205301c2702c070382801c0b0200703c2301c171dc074bc0b01c1b09c0702c1401c0430c0708c0601c0f02c070bc1701c0b03c0714c0801c4b0100705c0b01c040880702c5701ca736c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_16128 : ∀ i, 16128 ≤ i → i < 16384 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 16128) (count := 256) (packed := 0x200703c7b01c1702c070180f01c0b0280727c0a01d2f06c070080b01c0f0500702c1701c0403c070200401c1202c0705c1001c0b0980703c0c01d1723c070c00b01c4b0ec0702c1b01c1a05c070500a01c0f02c072cc5f01c0b03c0708c2701c570180744c0b01c1b14c0702d7f01c0a12c0730c0f01c1202c070100a01c0b0fc0705c0801c0f08c074ec0b01c2703c0702c0a01c8f0bc0706ccb01c2302c0703c0401c0b09c070600f01c17018070500b01c2f35c0702c0801c0f070070200a01c0a02c070381701c0b030070fc1c01c0a4bc0703c0b01c7706c0702c0f01c0403007028db01c0802c070102701c0b05c070383f01c0803c0706c0b01c170180702c5301c1408c0703c1b01c0202c070180f01c0b0080732c1701c230ec070480b01c0f0880702c0201c1b03c070501401c8702c0714c5701c0b06c0703c08)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_16384 : ∀ i, 16384 ≤ i → i < 16640 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 16384) (count := 256) (packed := 0x38c1b01cdb0180703c0b01c065ac0702c0f01c7b1dc0729c1701c1c02c0708d1701c0b0300705c2f01c9f03c070800b01c0406c0702c5f01c0409c0703c3b01c2802c070bc0f01c0b08c07028cf01c170100706c0b01c0f59c0702c0201c2303c070ec1b01c0a02c0709c1701c0b0280703c8f01c1614c0705c0b01c870bc0702c2701c1b050070482301c0f02c070280601c0b03c0760c1401c2f12c0708c0b01c170180702c0201c530ec070080f01c2702c0706c0401c0b1ac070181701c0f30c070200b01c1003c0702c0201c3b21c070202f01c2002c0703c0401c0b0800753c0f01c1b05c0735c0b01c0a0280702c7701c0f06c0709d1301c6b02c0715d4701c0b048070182301c0224c0703c0b01c0a0600702c0f01c0e38c0705c1401c5f02c070fc1b01c0b0bc073fc1c01c0803c070080b01d6705c0702c1201c27)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_16640 : ∀ i, 16640 ≤ i → i < 16896 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 16640) (count := 256) (packed := 0x1c06020070300601c0a02c0703c1701c0b35c070280f01c0a21c0705c0b01c235fc0702ccb01c0f24c070bc1401c1402c07068db01c0b05c072cc4b01c1b0600703c0b01c170fc0702c0f01c0606c0717c1801d2b02c070101001c0b09c0708c1701c0803c070300b01d6b1ac0702c2801c060500703c7701c1402c070600f01c0b14c070180201c0a05c0709c0b01c0f15c0702cc301c1703c070500401c1b02c0732c2701c0b23c0703c0a01c6b06c0745c0b01c530180702c2f01d3b0200705c2c01c0f02c070ec2301c0b03c0706c1201c27060070bc0b01c0405c0702c1b01d130480756c0f01c1702c07010a701c0b070070100801c0f0400715c0b01c1b03c0702c1701c3f08c0733d0701d7f02c0703c8701c0b2cc0709c0f01c230100712c0b01c180100702c2001c0f05c0706c2701c3b02c070289301c0b07007)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_16896 : ∀ i, 16896 ≤ i → i < 17152 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 16896) (count := 256) (packed := 0x3c070fc1701c1206c0721c0b01c040500702c0201c0a008070800f01c1c02c0708c0401c0b4bc0706c3f01c0f05c0717c0b01c0603c0702c1b01c17008070281001d8302c0703c0401c0b08c070100f01d47010070ec0b01c1b0780702c8701c0f41c0705c4b01c2702c070402801c0b028070793b01c3f0180703c0b01c0405c0702c0f01c0e0200706c2301c1702c07050ff01c0b45c070181b01c0203c0708c0b01c0e17c0702c1701c140280703c0401c1402c0705c0f01c0b27c070bc1401c3b010070280b01c0f06c0702c0c01c1003c070501001ce302c070b88f01c0b0c00703c6b01c2062c0706c0b01d4f12c0702c0201c270bc0715c1701c0f02c070280401c0b03c0705c2301c9309c070200b01c2f1ec0702c0a01c1b51c0708c0f01c7702c071ac5301c0b06c070ec5701c0f60c0723c0b01c0403c0702c1c)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_17152 : ∀ i, 17152 ≤ i → i < 17408 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 17152) (count := 256) (packed := 0x2c5301c1803c0705c8f01c0202c0717c1a01c0b09c0703c0201c0a040072cc0b01c2305c0702c2801c930ec0732c0401c0f02c0714c0401c0b03c0762cc301c7b0380706c0b01c220400702c1701c2f030070300f01c5702c0705c2701c0b1dc0708c1201c0f0a0070200b01c1003c0702c0a01c1b05c070801801c0a02c0703c3f01c0b06c0733c0f01c2708c070580b01cdb0c80702c3b01c0f14c070301701c2302c0706c0401c0b0200705c3201c020b00703c0b01da70180702c0f01c5f008075fc1a01c0c02c070102301c0b0200709c9f01c1703c071ac0b01d5b0bc0702c0201c1a06c0703c2701c4b02c074ec0f01c0b0fc0715c0201c2f2cc0705c0b01c0f0ec0702ccf01c1003c070a80e01d8f02c070601b01c0b05c0703c0201c23018071ec0b01c1732c0702c5701cc309c073fc2f01c0f02c0724c7701c0b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_17408 : ∀ i, 17408 ≤ i → i < 17664 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 17408) (count := 256) (packed := 0x1c0b1ec070102001ce303c070780b01cb330c0702c0a01c1005c0703c0401c2702c0708c0f01c0b058070194f01c1b12c070200b01c0f09c0702c0a01c3f03c0714c1701ccf02c070ec6b01c0b08c0703c0801c570400724c0b01c0a0780702d8f01c230fc0709c0401c0f02c0751c1b01c0b03c070100a01c17090070300b01c320280702d8b01c9f15c070bc0f01c1b02c0721c1701c0b028071ec0a01c0f06c0705c0b01c0603c0702c0201c2735c070fc9301c3b02c0703c4b01c0b05c0706c0f01c0809c070d00b01c1708c0702c1b01c0f028070203f01c5302c070798301c0b028070401701c0227c0703c0b01c1b0100702c0f01d670080753c3b01c1402c0730c1801c0b29c071dc2301c1603c070480b01c4b0380702c2f01c170200703ce301c3f02c070100f01c0b050070101b01cd73fc070bc0b01c0f01007)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_17664 : ∀ i, 17664 ≤ i → i < 17920 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 17664) (count := 256) (packed := 0xbc0702c0a01c0f020070200e01c0202c071ec2701c0b51c0706c5301c170ec0703c0b01c230500702c0f01c4b028070208701c0802c070901701c0b4ac071ac0c01c2703c0705c0b01c1b41c0702c2301c570a00703c2f01c0802c070100f01c0b05c0708c1601c0236c070200b01c0f0100702c8f01d7f03c0706c1801c5f02c07010cf01c0b15c0703c1701c0c08c071dc0b01c3f0b80702cff01c061600727c2701c0f02c0763c0e01c0b03c070ec0201c0205c0712c0b01c0e06c0702c2601c171ac070200f01c2f02c0723c2301c0b0200756c1e01c0f0600706c0b01c0603c0702c4b01c5309c0705c1b01d0702c0703c5f01c0b0ec070100f01c165ac070080b01c6b05c0702c0201c0f08c07008a701c1702c0709c2401c0b06c070bc0a01c231dc0703c0b01c0a21c0702c0f01ccb44c070300e01c1402c0705c14)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_17920 : ∀ i, 17920 ≤ i → i < 18176 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 17920) (count := 256) (packed := 0x180401c0b05c074ac0a01c0f35c070500b01c1703c0702c3b01c060300709c2e01c8702c0703c5301c0b0fc070280f01c080280706c0b01c3c53c0702c2f01c0f33c0741c1b01c1c02c0729c0601c0b08c07010e301c4b05c0703c0b01c5f0680702c0f01c17070070480601c7b02c070291301c0b06c070fccb01c1603c070280b01c0e0ec0702c1601d4760c0703c2301cd702c0706c0f01c0b048070903f01c020180708c0b01c0f05c0702c1c01c2f03c0724c0601c1702c070600601c0b14c0703c2701c1b5fc070300b01c0608c0702c1701d1706c0759d3b01c0f02c0705c0401c0b03c070382f01c3f0180715c0b01c270100702c1601c0605c070580f01c8f02c070bc1b01c0b09c0717c2301c0f0fc070ec0b01d8b03c0702c0a01cdb1b80708c1701c1b02c0703c0a01c0b0800705c0f01c1406c0709c0b01c04)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_18176 : ∀ i, 18176 ≤ i → i < 18432 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 18176) (count := 256) (packed := 0x1c0e17c0702c0a01c1727c0745c3f01c0f02c070501001c0b03c070183001c1b0b0070500b01c231ac0702c9301c8f06c0705c0f01c3b02c070181001c0b32c0709c2a01c0f028070280b01c5703c0702c2301ca7070070302701c1702c0703c1b01c0b0080708c0f01c6b040070200b01c1a0380702c1701c0f0bc070303b01c1b02c0705c2e01c0b070070192b01c1606c0703c0b01c2f0280702c0f01cff05c070ec1a01c2302c070180a01c0b12c0706c5f01c1403c070280b01ccb0280702c1b01c0e2cc0703c1701d5b02c0709c0f01c0b0200705d6b01d83040070280b01c0f0180702c2701c0603c070bc6b01c0c02c070383f01c0b30c0703c0201c17038070800b01c360180702c7701c3b08c0706c7b01c0f02c070281701c0b03c070381b01c230bc0705c0b01c0609c0702c9f01cb363c0723c0f01d2f02c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_18432 : ∀ i, 18432 ≤ i → i < 18688 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 18432) (count := 256) (packed := 0x2c073fc0f01c0b0a80706c2f01c140780738c0b01c0f0180702c1701c2703c0712c9f01c0802c0705c2201c0b0200703c0a01c0209c070080b01c1b0600702c5301c1e05c074bd4f01c0f02c070384b01c0b03c0730c1201d2b24c0729c0b01c0a0bc0702c3f01c230280706c0f01cdb02c0714c1801c0b0ec0705c1b01c0f15c0732c0b01c0403c0702c7b01c04020070482301c0202c0703c2801c0b030070180f01c170600708c0b01c2706c0702c0201c0f0080762c2f01d6702c0733c1701c0b09c070180801da70400703c0b01c0608c0702c0f01d070fc071dc1b01c0202c071ac3b01c0b05c0715c1201c0803c0709c0b01c1736c0702cd701c1b21c0703d2f01c0a02c070ec0f01c0b06c0724c1701c0a23c0753c0b01c0f0180702c5701c7b03c0708c0a01c2f02c0706c0401c0b56c0703c1c01c2705c070480b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_18688 : ∀ i, 18688 ≤ i → i < 18944 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 18688) (count := 256) (packed := 0x3c0b01c2806c0702c0f01c1e4bc070bc1701c1c02c0736c7701c0b0280705c1401c3f03c0706c0b01c230100702d1301c040200703c1b01c0a02c070180f01c0b23c070101201c170bc0712c0b01c0f51c0702c2301c1b03c070080401c0a02c071dc1701c0b06c0703c2001c080400705c0b01c0e0680702c4b01ccf15c0714c0601c0f02c0706c9301c0b03c070280201c0208c070ec0b01c170180702c2701c2430c070200f01c2302c0717c0601c0b5ac070501701c0f038070bc0b01c0e03c0702ce301c0606c070298f01c2702c0703c2301c0b0200744c0f01c1205c070580b01c0e09c0702c0c01c0f0500721c0e01c2002c070101b01c0b33c0727d8b01c3b12c0703c0b01c3f0400702c0f01c2f08c0705c1e01c1b02c070405701c0b17c070180c01c2303c070480b01cd705c0702ca701c040980703c2401c17)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_18944 : ∀ i, 18944 ≤ i → i < 19200 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 18944) (count := 256) (packed := 0x1c1202c0703c1701c0b0480732c0f01c1b0880705c0b01d1312c0702c0801c0f06c070ec1a01c0c02c0708c3f01c0b05c0769c2701c0a0380703c0b01c170400702c0f01c5736c071ac0e01c2f02c070381b01c0b08c070181701c9303c070080b01c270100702d1701c230ec0703c0a01c1b02c0712c0f01c0b09c074ec1401c1405c070300b01c0f0180702c8701c1703c070482301c0a02c0759cb301c0b0fc0703c4b01cff0100708c0b01c380180702c1b01c0e24c0705ccf01c0f02c070102701c0b03c070110701c0a1ac0723c0b01c1b05c0702c3b01c040bc0735c0f01c1702c0715c1401c0b008070fc0a01c0f14c071ec0b01c2f03c0702c1701c4b17c0706c0e01c0a02c0703c1001c0b0080763c0f01c9f038070200b01d7f0b80702c2601c0f05c0708d5b01c2002c070282f01c0b0200709da701c5f29c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_19200 : ∀ i, 19200 ≤ i → i < 19456 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 19200) (count := 256) (packed := 0x1dc070300b01c9f35c0702c1b01c0409c070480f01c4b02c070d82801c0b41c070400a01c0f05c070080b01c1b03c0702c5f01c174ec070080a01c1202c0703c2801c0b12c070380f01c7730c070080b01c040180702c2301c0f0300705c0601c1202c070103b01c0b27c0708c1b01c080180703c0b01ca705c0702c0f01c871ac0738c3f01c1702c070bd6b01c0b2cc070181c01c2603c0714c0b01c0e06c0702c1701c040300703cff01c2302c0705c0f01c0b020070407b01d5b0380706c0b01c0f0bc0702c0c01c1003c0709c1b01c3f02c070402301c0b0200703c7701c2f17c0715c0b01c140500702c1c01c1b050070481701c0f02c0745d6701c0b03c0705c0a01c8f028070200b01c240600702c1c01c2708c070080f01c5f02c0706c1401c0b60c071dc0a01c0f09c0727c0b01c5303c0702c0201c0e0500730c3b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_19456 : ∀ i, 19456 ≤ i → i < 19712 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 19456) (count := 256) (packed := 0x5c9301c1202c070181801c0b3fc0703c5f01c140380706c0b01c2705c0702cc301c0a030070301b01c0f02c0708c7b01c0b03c07028cf01c320c80735c0b01c3f4ac0702c1701c1b0080717c0f01c2802c0705c2f01c0b06c070601401c0f0ec0709c0b01c4a03c0702c0c01c2305c070bc5301c6b02c0703c2701c0b0480729c0f01c3b050070780b01c240280702c0c01c0f32c0744c1701c0802c070100401c0b69c0705c0201c1b0bc0703c0b01d3b0600702c0f01c9306c070080601c0c02c0721c0601c0b0480712c3b01c1703c075fc0b01c0608c0702c3f01c1845c0703c8f01c0202c075ac0f01c0b0080709c3401c080780705c0b01c0f0280702c2f01c0403c070482701c1b02c070600a01c0b05c0703c2301c0206c070bc0b01c1756c0702c1e01c3f0300708cdb01c0f02c0753ce301c0b03c0706c1701c53)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_19712 : ∀ i, 19712 ≤ i → i < 19968 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 19712) (count := 256) (packed := 0x1c1b03c070080b01c040500702c2701c3b05c0703d1701c5302c070100f01c0b29c070fc0201c6b0400717c0b01c0f24c0702c1201c9f03c070301701c2702c070381b01c0b0080703c3f01cdb028070200b01c1a09c0702c2301c0e0a8070088701c0f02c0723d3b01c0b03c0708c0201c1706c070200b01c140180702c5301dbf0300709c0f01ca702c070101701c0b0bc0706c1601c0f08c0705c0b01c1003c0702c1b01c18008070486b01c2302c0703d0701c0b05c070b00f01c0a0fc070080b01c170ec0702c1401c0f38c070098301c1402c0732c2301c0b59c0715c1701cb309c0703c0b01c3b0280702c0f01c0e0200706cd701c0802c070601401c0b030070bc1b01c8703c070fc0b01c770180702c5701c1708c0703c0401c0202c071ec0f01c0b048070682701c230180762c0b01c0f06c0702c0201c2203c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_19968 : ∀ i, 19968 ≤ i → i < 20224 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 19968) (count := 256) (packed := 0x1ec0724c0a01c3f02c070eda701c0b030073fc0801c170680703c0b01c1b32c0702c0f01c5302807028a701c0202c0708c1701c0b0c0070884b01c5703c0705c0b01c0623c0702c0a01c0a1dc0703c1a01c8702c070380f01c0b05c0759c1b01c27018070200b01c0f44c0702c0801c2303c070502c01c3b02c070fcdb01c0b17c0703c1701d7f050070a80b01c0406c0702d2b01c2f058071ec2301c0f02c071ac3f01c0b03c0709c0801d0705c0706c0b01ccf0280702c0a01c170200714c0f01d6b02c070281401c0b078070d82f01c0f028072cc0b01c0603c0702c1601c1b0080705c7b01c2602c0703c2201c0b06c0738c0f01c28068070480b01d4705c0702c0201c0f09c070281401c1702c0706c5701c0b0fc070602301c020180703c0b01d2f0bc0702c0f01cd70ec0708c5f01c0202c0705d8f01c0b078070280a)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_20224 : ∀ i, 20224 ≤ i → i < 20480 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 20224) (count := 256) (packed := 0x41c1201c0f0400706c0b01c1703c0702c3f01c043fc070981b01c7702c0703c0401c0b36c070bc0f01c0c038074bc0b01c2329c0702c0801c0f0800709d6b01c1402c0769c0601c0b06c070103b01c2805c0703c0b01c102cc0702c0f01c170bc0732c4b01c9f02c0706c1e01c0b15c0708c0a01c1203c070580b01c2f60c0702c1e01c270fc0703c2e01ce302c0730c0f01c0b0280721c5301c1b08c070280b01c0f05c0702d4701d5b03c070a07701c1702c070182f01c0b0ec0703d6701c4b010070700b01cb327c0702c1701d8b050070bdbf01c0f02c0705c1b01c0b03c070782701c5c028070080b01c0e12c0702ccf01c7b05c071dc0f01c1b02c070380401c0b00807010c301c0f06c070700b01c2703c0702c1c01c6b08c070501701c0a02c0703c3b01c0b09c0705c0f01c2314c0736c0b01c060380702c1b01c0f)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_20480 : ∀ i, 20480 ≤ i → i < 20736 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 20480) (count := 256) (packed := 0x1c1706c071ac1401c0f02c070bc1401c0b03c070381601c27050070080b01c280780702c0801ccb0800705c0f01ccf02c0708c1b01c0b048075fca701c0f17c070fc0b01c1403c0702cb301c0a028070081a01c1702c0703c0601c0b08c0709c0f01c2f06c070200b01c3b15c0702c1701c0f008070502701c5f02c0705d4f01c0b0580706c1c01cd71ac0703c0b01c1e0400702c0f01c0e05c075ac2301c0c02c0729c5301c0b008070401201c0203c0708c0b01c1b1ec0702c9301c0a09c0703c1701c1602c070100f01c0b63c0705c0a01c1e068070ec0b01c0f08c0702c9f01c0a03c0706d1301c4b02c0709c5f01c0b0bc0703c1b01c17068076fc0b01c1a0400702c2701c8f028070205701c0f02c070181701c0b03c0751c2301d170ec0705c0b01c1406c0702c0a01c1e21c0708c0f01c2702c070880a01c0b05c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_20736 : ∀ i, 20736 ≤ i → i < 20992 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 20736) (count := 256) (packed := 0x71c071dc1601c14018074ec0b01c0f6fc0702c1701c1003c073fc0601d4f02c0705c0e01c0b44c0703d8301c120bc070200b01c230380702c1401c2705c0706c3b01c0f02c070380401c0b03c070781b01c0209c0745c0b01c5f0400702c2301c06030070ec0f01c3002c0762ccf01c0b0080705c0201c0f21c070280b01c6b03c0702c2f01c040300712d7f01c9302c0703c2401c0b1dc070fc0f01c1708c0706c0b01c0a0180702c0201c0f0ec074ac1b01c2302c070101701c0b028070403f01c1e51c0703c0b01c270a00702c0f01c1b0300715ce301c0c02c070282301c0b05c0714c8f01c4403c070200b01c170100702c4e01c2f27c0703c1401c0202c0706c0f01c0b0780717c1701c3f0600709c0b01c0f0400702c3b01dc703c0721c0401c0202c070182701c0b0480703c2f01c1b05c070080b01c040400702c0a)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_20992 : ∀ i, 20992 ≤ i → i < 21248 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 20992) (count := 256) (packed := 0x2c0f01c0424c070fc1701cc302c0744c8f01c0b0bc0705c0801c0c03c0759c0b01dcb14c0702c1201c1b33c0703c2701c2f02c0708c0f01c0b06c071ed2f01c17028070200b01c0f0380702ca701c1003c070800601c5302c0706c1701c0b08c0703d8f01c7715c0705c0b01c0a38c0702c2001c2309c0760c1a01c0f02c070180e01c0b03c070bc7b01c1b53c070700b01c170380702c1201c1806c072cc0f01c0802c0709c3b01c0b0200727c1701c0f36c0708c0b01c0603c0702c2701c060bc070080601c1602c0703c1b01c0b0200715c0f01c0805c070200b01c2f08c0702c4b01c0f0580717c0a01c1b02c070fcd701c0b050071ac7701ce306c0703c0b01c1409c0702c0f01c180580705c9f01c1202c070102f01c0b23c0706c2301c7b03c070080b01c1405c0702c1b01c2841c0703d2b01c1702c070100f01c0b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_21248 : ∀ i, 21248 ≤ i → i < 21504 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 21248) (count := 256) (packed := 0x1c0b050070380f01d8b09c0705c0b01c100fc0702c0201c0f0c807029a701c0a02c070181b01c0b05c0753c2801c5714c0703c0b01c170100702c0f01d3b5fc070701e01c1b02c0771c1001c0b008070101701c4b03c070ec0b01c3c0180702c2301c5315c0703c6b01c0202c070bc0f01c0b32c0706c0201c3e05c070280b01c0f12c0702c1b01c1703c070285f01cb302c0738c0e01c0b09c0703c0c01c8f08c070080b01c1b0bc0702c0201c870500705c0e01c0f02c070780e01c0b03c074bc2001c2f0100709c0b01d1705c0702c0c01c3f0480706c0f01c1702c0712c2301c0b1ec070501b01c0f060070a00b01ccb03c0702c1701c140fc0714c2f01d2b02c0703c5701c0b048070180f01c27010070200b01c1806c0702c5801c0f05c070a00401cd702c0741c3201c0b1ac070ec0801c230100703c0b01c2217c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_21504 : ∀ i, 21504 ≤ i → i < 21760 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 21504) (count := 256) (packed := 0x36c0702c7701c93058070500f01c7b02c074acb301c0b27c070106b01c0f05c073fc0b01d8303c0702c0801c1709c0706c1a01c2a02c0703c2f01c0b14c070680f01c3f018070780b01c1a21c0702cd701c0f62c0705c2801c2602c0709ca701c0b08c070f1cb01c0c0fc0703c0b01c5305c0702c0f01c23008070488f01c1702c072cc0a01c0b4bc07011bf01d1303c0706c0b01c0a0600702c1701c060080703c1b01c2702c0705c0f01c0b12c070111701c140280708c0b01c0f09c0702cff01c1b03c0729c0401c1e02c0715c1401c0b06c0703c5301c0a0100727c0b01c1008c0702c2f01c040780709c1701c0f02c0706c0601c0b03c0705c1c01c0856c070bc0b01c040ec0702c1601c060080736c0f01c1e02c0724c0401c0b17c0730c2301c0f078070280b01c3b03c0702d6b01c2706c0708c4b01c0802c0703c17)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_21760 : ∀ i, 21760 ≤ i → i < 22016 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 21760) (count := 256) (packed := 0x23cc301c0b2cc0703c2701c08028071ac0b01c0405c0702c0a01c1b0080712c2f01c0f02c070fc3b01c0b03c070289f01d470280724c0b01c230180702c1701d8f020070300f01c0202c0705c3f01c0b09c070101601c0f028070200b01c0a03c0702c2301ccf05c071ec0401c1602c0703c2201c0b0bc0708c0f01c1b0100709c0b01cd70280702c0c01c0f06c0756c1701c2f02c070502701c0b0080705c3001c4e08c0703c0b01c4b0400702c0f01c7723c076fc7b01c2302c070101b01c0b0fc070280a01c1703c0715c0b01ca70780702c0a01c6b12c0703c3c01c1b02c075fc0f01c0b33c070bc0801c0206c0705c0b01c0f0380702c3401c0403c070703b01c1402c070280a01c0b05c0703c1e01c080280714c0b01c1741c0702c1b01c1008c070ec2701c0f02c070281401c0b03c0712c1701c2363c070200b01c1b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_22016 : ∀ i, 22016 ≤ i → i < 22272 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 22016) (count := 256) (packed := 0x1c280380702c2f01c3f05c0703c0a01c0a02c0709c0f01c0b008070780c01c0a0ec070bc0b01c0f4ec0702c2701c0e03c0735c1701c1b02c0708c0401c0b0500703c1201c3b06c0712c0b01c280100702c0201c0414c070081001c0f02c0736d1301c0b03c0706c0c01c170b8070700b01c0a09c0702c1b01c23008070fc0f01c8702c070381701c0b028070103b01c0f0680705c0b01c1b03c0702c0801dd30080709c2301c0202c0703c1801c0b05c070ec0f01dc70600708c0b01c1724c0702d8301c0f69c0706c7701c0802c070bd2f01c0b21c0729c1701c0817c0703c0b01c3808c0702c0f01c27058070505301c3f02c071095b01c0b0ec070905701c0a03c0738c0b01c1e06c0702c6b01c171ec0703c1801c5f02c070780f01c0b0300714c2301c2f45c0706c0b01c0f0180702d7f01c3603c0705c1b01c0202c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_22272 : ∀ i, 22272 ≤ i → i < 22528 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 22272) (count := 256) (packed := 0x2c070400601c0b09c070bc5f01c1738c0703c0b01c0412c0702c0f01c1021c0706c0401c5702c073fc1701c0b020070181b01c0203c0705c0b01c230500702d6701c220bc0703c0e01d1302c0751c0f01c0b05c070180a01cb315c070480b01c0f06c0702c2301d0703c0723c0601c1202c0712c0a01c0b29c0703c1701c270100706c0b01d5b0ec0702c0a01c1836c0724c1b01c0f02c071dc2f01c0b03c070104b01d3b05c070800b01c3b0180702c0801c17078070bc0f01c2302c070c86b01c0b06c0709cff01c0f72c071380b01c0403c0702c0201c0471c0705c2701ca702c0703c2301c0b4ac070680f01c320bc070200b01c5f05c0702c3f01c0f020071accb01c1702c070100a01c0b0280760c2a01c1b30c0703c0b01c0623c0702c0f01c9f06c070301001c3002c0705d8b01c0b05807018b301c2303c070300b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_22528 : ∀ i, 22528 ≤ i → i < 22784 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 22528) (count := 256) (packed := 0x5ac0b01c1703c0702c9301c1b0980721c0a01c2702c0703c0a01c0b06c071dc0f01c570680717c0b01c0a09c0702da701c0f0200738cdb01c3b02c0706c0601c0b12c070fc0a01c2f05c0703c0b01c040180702c0f01c1715c0709d3b01d2f02c070688701c0b08c070683f01c1b03c0730c0b01c0627c0702c0801c2306c0703c2f01d8b02c071900f01c0b078070b81c01c12038071ec0b01c0f05c0702c0201c2703c070ec2301c1702c070381b01c0b1dc0703d4f01c3f09c0708c0b01c930100702c1701c0632c070984b01c0f02c0705c0401c0b03c070180201c0206c070300b01c1408c0702cc301dcb05c0745c0f01c2f02c070785701c0b0700706c2701c0f41c070080b01c8703c0702c1b01c3b0980763c1701c0a02c0703c0601c0b0080705c0f01c4b2cc070fc0b01c1b0600702c1401c0f1ac0708c0e01c0c)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_22784 : ∀ i, 22784 ≤ i → i < 23040 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 22784) (count := 256) (packed := 0x1c0f02c0717c1b01c0b03c071ec3b01c3a0bc0714c0b01c0e0780702d1301c5759c0705c0f01c1b02c0727c0601c0b030070ec0201c0f06c070080b01c2303c0702dbf01cc3020075fcd701c1702c0703c0401c0b15c0706c0f01c02060070780b01c1a63c0702c1701c0f12c070280601c0c02c0705c1e01c0b0ec0708c8f01c770b80703c0b01c1b29c0702c0f01c1e05c070582701c1202c070fc0e01c0b008070682001c2603c070800b01c530a00702c3a01c5f0300703c1701c2302c0715c0f01c0b0480705c1b01cff62c0735c0b01c0f45c0702c1e01c2f03c0733c2801c0a02c070382301c0b1ac0703c0a01c170500774c0b01c2806c0702c0a01d67028070980601c0f02c0709c1701c0b03c070182f01c0c0100705c0b01c060100702c2701c1808c070300f01c6b02c070bc1401c0b05c070112b01c0f1ec07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_23040 : ∀ i, 23040 ≤ i → i < 23296 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 23040) (count := 256) (packed := 0xb00723c0b01c0f0ec0702c1701c1403c0706d4701c2f02c0705d8301c0b0080703c1b01c0c0b8070280b01c3b0780702c3f01c2205c070480401c0f02c0708c1e01c0b03c070180201c0a4ac070480b01d0706c0702c0201c2717c070480f01c0802c070189301c0b08c0705c0c01c0f09c0706c0b01c0603c0702c2801c2338c070301b01c0202c0703c0401c0b4ec070100f01c1712c070ec0b01ccf1ac0702c0201c0f0bc074bc2301d8f02c070101701c0b06c070682701c535ac0703c0b01c2f53c0702c0f01c0a04807008ff01ccb02c0706c0401c0b05c070381601c6b03c071dc0b01c1708c0702c8701c1e0280703c5701c0802c0729c0f01c0b09c070181701c1b038070080b01c0f2cc0702dd301c0403c070bc3f01c9302c070684b01c0b0c00703c2301c1c05c0709c0b01c100280702c1201c170080708c04)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_23296 : ∀ i, 23296 ≤ i → i < 23552 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 23296) (count := 256) (packed := 0x8c1701c1602c0712c0a01c0b06c0705c0c01c0803c074ac0b01c570380702c7701cb30480703c1401c0202c0706c0f01c0b3fc0709c2f01c1717c0736c0b01c0f1180702c0c01c0603c071102701dc702c070bc1701c0b0780703c0201c1b0a00705c0b01c1830c0702c2301c1406c070980a01c0f02c070401401c0b03c0708c2801c300280751c0b01c170bc0702c1401c3b09c0732c0f01c0a02c0745c1b01c0b0480738c1701c0f08c070080b01c2e03c0702c0801c040200715c9f01c1b02c0703cdb01c0b028070600f01c0c05c070780b01c3f69c0702c2701c0f0080759c2f01c0802c070502301c0b41c0706c5701c020900703c0b01c100fc0702c0f01ca70200705c0e01c2702c070407b01c0b028070406b01d6b03c0712c0b01c1b05c0702c0201c0608c0703c5301c1702c070400f01c0b0bc070100801c23)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_23552 : ∀ i, 23552 ≤ i → i < 23808 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 23552) (count := 256) (packed := 0x1c231ac0705c0b01c1877c0702c1401c0f028072cc8f01c1b02c070502f01c0b05c070180a01c8706c0703c0b01c1751c0702c0f01c0e008070bcc301ce302c0708d0701c0b0a00706c1701c0803c070300b01c5f72c0702c1b01ccb0080703c4b01c0a02c0724c0f01c0b08c0723c2701c9f05c070c80b01c0f21c0702c1c01c1703c0744c7b01c1c02c070ec0e01c0b0300703d6b01c0c33c070500b01c2714c0702ca701c0a0080705c2301c0f02c070380401c0b03c070fc1b01c4b6fc0708c0b01c0e05c0702c2f01c77028070e80f01c1702c070b82401c0b56c070183f01c0f0100709c0b01c0603c0702c1701d2f2cc070201001c3b02c0703c2701c0b0f80717c0f01c0a1180706c0b01da70400702c0a01c0f05c070201b01c7b02c0721c1801c0b008070282301c270100703c0b01ddf0380702c0f01c1b03007)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_23808 : ∀ i, 23808 ≤ i → i < 24064 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 23808) (count := 256) (packed := 0x12c0706c0f01cb302c070100401c0b30c070681b01c0f05c070ec0b01de303c0702c0801c17048070fc1001c0202c0703c1001c0b008073fc0f01d07028070080b01c2306c0702c2601c0f09c0705c3f01c7702c07010cf01c0b0bc0712c1201c020ec0703c0b01d2b05c0702c0f01d4f0a8070481b01c1702c0709c6b01c0b0500708c0c01c3b03c0727c0b01c060100702c1701c1b35c0703c1401c3f02c0705c0f01c0b06c070385f01c0c08c070200b01c0f0180702d2f01c0603c071ac8701c2302c0706c3c01c0b0200703c3b01c20028070580b01c0a09c0702c1401c531ec0717c1701c0f02c070102301c0b03c0705c0201c1b0a0070280b01d8b0380702c1401c1e06c0709c0f01c1402c070fc0601c0b12c070511301c0f32c070c00b01c2f03c0702c0201c1808c071dc1a01c0202c0703c1701c0b0ec074ec0f)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_24064 : ∀ i, 24064 ≤ i → i < 24320 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 24064) (count := 256) (packed := 0x3d7f01c23018070bc0b01c3f05c0702c1201c3b33c070080401c0f02c0706c5301c0b03c070382701c0812c071400b01d3b0fc0702c1701c143fc070080f01c0c02c0705cd701c0b15c0745d4701c0f0380714c0b01c2703c0702c3b01c2f05c0774c2c01c3002c0703c7701c0b08c071ac0f01c080180769c0b01c320400702c8f01c0f0780712c1701c0802c070681b01c0b0300705c2f01c260100703c0b01c9f0380702c0f01c06058070702301c1b02c070bc2701c0b14c0771c0a01c1703c0708c0b01c040ec0702c0201c0a63c0703d5b01cc302c0723c0f01c0b53c0706ccb01c270900705c0b01c0f08c0702c1b01c3f03c070511701c0c02c070380601c0b05c0703c0a01c2f028070200b01c170100702c0201c0e0fc0729c9301c0f02c070880601c0b03c0709c1701c28068070500b01c6b17c0702c7b01c06)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_24320 : ∀ i, 24320 ≤ i → i < 24576 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 24320) (count := 256) (packed := 0x1c0405c0703c2801c1b02c070ec0f01c0b008070503f01c1406c070c80b01c0f38c0702c3001c4b03c070201701c1c02c0709c0401c0b0580703c9301c020280744c0b01c2315c0702c1b01c0421c070200401c0f02c070381801c0b03c0714c0801c17018071ec0b01c1b0500702c2301cdb030070280f01c2702c0753c1701c0b0800708c0a01c0f0fc0705c0b01c0a03c0702c1e01c1a0300706c0601c0a02c0703c2401c0b05c0730c0f01ce308c0712c0b01c1723c0702dcb01c0f29c0709c3b01c2302c07038b301c0b1dc0741c1701ccf0bc0703c0b01cff06c0702c0f01c06050070ec5701c6b02c070a02301c0b0c00721c1201c5303c0706c0b01c0e4bc0702c0201c170200703c1b01c8f02c070400f01c0b17c070389f01c1e09c070080b01c0f0180702c2f01c1b03c0705c1401c0a02c072cdbf01c0b06c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_24576 : ∀ i, 24576 ≤ i → i < 24832 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 24576) (count := 256) (packed := 0x50070501b01c170180703c0b01c270bc0702c0f01c040780736c0401c0202c070401701c0b09c0735c7b01c2f03c0705c0b01c0406c0702c5301c8f0080703c1001c0c02c0708c0f01c0b05c070183b01c4b1dc0706c0b01c0f1ac0702c0a01c1803c074ec1b01c0a02c0714c2701c0b08c0703c1701c120c8070200b01cc312c0702c1e01c1b030070480401c0f02c0733c8701c0b03c070101401c2705c070500b01d7f0c80702c0201c170a00715c0f01c1c02c0706c0401c0b0bc070100201c0f0500708c0b01c1003c0702c1401c9f14c0705d1301c2f02c0703cff01c0b0fc0709c0f01c1b69c0732c0b01c0a05c0702c0201c0f06c070302701c1702c0760d6701c0b070070384b01c021ec0703c0b01c220100702c0f01c240700724c6b01c1e02c0705c1b01c0b020070bc2301c5f03c070580b01c870400702d2b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_24832 : ∀ i, 24832 ≤ i → i < 25088 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 24832) (count := 256) (packed := 0x2c2701c100f00708c1e01c5702c0703c0601c0b44c070500f01c0a4ec070580b01c7727c0702c5f01c0f070070200e01c2702c070601401c0b0480724c0201c1b05c0703c0b01c2309c0702c0f01c1706c0730c1401c0802c0756c0a01c0b60c0717c0801c1203c070bc0b01c3b0a00702c2301ddf6fc0703c0401c4b02c070a00f01c0b1ec0708c0201d4f060074bc0b01c0f05c0702c9301c0a03c070fc0a01c1702c075ad1701c0b12c0703cb301ccb06c070080b01dd30180702c1701c2741c070303f01c0f02c0705cc301c0b03c0706c6b01c0809c070ec0b01d4714c0702c1b01c0405c0727c0f01c0a02c070602301c0b5fc070282f01c0f028071dc0b01c1b03c0702c0201d2b058070781701c3f02c0703c2c01c0b0080705c0f01da70ec070800b01dc70280702c3e01c0f08c0706c4b01ca702c070600a01c0b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_25088 : ∀ i, 25088 ≤ i → i < 25344 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 25088) (count := 256) (packed := 0x1c0b03c070105f01c2306c0709c0b01c060380702d0701c0e0200705c0f01c1602c070402701c0b0080706c1e01c0f010070080b01c0603c0702c1b01c0a15c0717c3b01c1702c0703c4b01c0b23c070bc0f01c274bc075fc0b01c1b0780702c1701c0f050070ec0a01c9302c0705c2201c0b08c0732c0801c0878c0703c0b01c3f62c0702c0f01c2305c0706ccf01c0802c071ec0401c0b0480709c1b01dbf03c070280b01c2f0fc0702c1601d830ec0703c1701c0202c0741c0f01c0b0700705d5b01c1e24c0708c0b01c0f06c0702c0801c3b03c07020a701c1602c070382f01c0b59c0703c3001c1714c0706c0b01c5f08c0702c0c01c1a09c070bc1b01c0f02c070101701c0b03c070381201cb30780705c0b01cd71dc0702c3b01c1b72c070480f01c1402c0709c1a01c0b05c0712c2301c0f0bc0745c0b01c1703c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_25344 : ∀ i, 25344 ≤ i → i < 25600 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 25344) (count := 256) (packed := 0x9c0702c1701c5703c0708d8301d0702c0705c1801c0b0fc0703c2f01c1c0180717c0b01c0406c0702ce301c1405c0709c1e01c0f02c070bc6b01c0b03c07060d701d8f0380706c0b01c2333c0702d3b01d5b27c0771c0f01c0c02c070285301c0b0080705c8701c0f028070780b01d1703c0702c2301c1b030071ac0401d6b02c0703c8f01c0b06c0708c0f01c1709c0714c0b01c1817c0702c0801c0f1dc070292b01c0a02c0706c1701c0b028070182001c0208c0703c0b01c180400702c0f01c060280735c2f01c2302c070ec1001c0b05c070602701c1b03c0723c0b01c1729c0702cff01c7706c0703c1801c7b02c070180f01c0b14c0751c1701c020fc072cc0b01c0f0100702c0201c8703c070280401c1402c0727c1b01c0b09c0703c0201c1205c070200b01c530280702cdb01c1708c07070cb01c0f02c0744c0a)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_25600 : ∀ i, 25600 ≤ i → i < 25856 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 25600) (count := 256) (packed := 0x6c2f01c0b0580705ccf01c2303c070480b01c0a12c0702c0201ca70580703d8b01c0c02c070280f01c0b028071ac0201c170a0070300b01c0f15c0702c0201c1403c07021cb01c3f02c0708c1701c0b0300703d1701c870bc0705c0b01c180100702c0201c7b028071482701c0f02c0712c1b01c0b03c07039c701d13078070c00b01c172cc0702c0a01c23028070700f01c1b02c070180601c0b0280714c1701c0f06c0715c0b01c0603c0702c2f01c5f09c0777c2301c0802c0703c0401c0b0080706c0f01c3b05c0708c0b01c040400702c1b01c0f36c070485701c0a02c0709c3f01c0b07807010a701c020780703c0b01c1b08c0702c0f01c4b32c0705c7701c3402c070114f01c0b0300774c3b01c8f03c0762c0b01c2205c0702c0a01c2f24c0703c5f01c1702c070100f01c0b048070ec1b01c530400730c0b01c0f)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_25856 : ∀ i, 25856 ≤ i → i < 26112 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 25856) (count := 256) (packed := 0x1c570380702c0201c0f0300708c0401c4b02c070100401c0b05c0706cc301c9f0780703c0b01c171ec0702c0f01c270ec070780401c0c02c070280e01c0b0bc070281701d6703c0756c0b01c1b0600702c3f01c3b17c0703c4201c2f02c070600f01c0b1ac0772c0201c0a05c070700b01c0f0100702c2301c1703c0706cdb01c0802c070607701c0b0280703c1b01c5f038070200b01c0e0680702c3b01c3f0280705c1a01c0f02c0714c0a01c0b03c070bde301c2608c070580b01c2705c0702ccb01c040fc0733c0f01c1702c071dd8f01c0b09c070285701c0f0600706c0b01c0603c0702c1701cff0bc070481b01c0a02c0703c2301c0b69c070600f01c1238c0709c0b01c2f0ec0702c7b01c0f05c070fc2201d4702c076fc2701c0b06c074bc0a01c4b0280703c0b01c3b35c0702c0f01c0608c070281701c1402c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_26112 : ∀ i, 26112 ≤ i → i < 26368 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 26112) (count := 256) (packed := 0x2c070d92b01c0b0780709c7701c0f05c0724c0b01c0403c0702c8f01c17030070202701dd302c0703c3b01c0b6fc070400f01c080fc0706c0b01c4b0500702c1c01c0f0200705c1b01c0202c0708d1301c0b0c0071dc0201c6b0380703c0b01c1405c0702c0f01c1b09c070709301c1702c0723c0601c0b06c070682f01c0c03c070fc0b01ccf32c0702c1701c230300703c0601c0202c0705c0f01c0b0280715c1401c1659c070980b01c0f0280702c2701d8b03c0714c2301c3b02c074ad4701c0b0280703c0201c1b45c0708c0b01c060bc0702c5701cb306c070081701c0f02c0730c5f01c0b03c0705cff01c2f018070780b01c3f08c0702ca701d3b020070300f01ccb02c070181b01c0b030070180a01c0f53c0763c0b01c7b03c0702c1e01c9323c0709c2f01c1b02c0703c1701c0b21c0736c0f01c0806c0705c0b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_26368 : ∀ i, 26368 ≤ i → i < 26624 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 26368) (count := 256) (packed := 0x480b01c2c05c0702c4b01c6b0bc0708d7f01c0f02c070683f01c0b03c070281c01c1b0ec0759c0b01c2f0280702c1701d6b06c0729c0f01d1302c0705c1001c0b74c0733c2701c0f010070980b01c2303c0702c1e01dbf05c07070b301c3a02c0703c1b01c0b63c070380f01c081dc070080b01c270400702c2301c0f21c070bc1701c1b02c070680a01c0b09c0705c3b01c7b06c0703c0b01df724c0702c0f01c0a050070700a01c8f02c070281001c0b27c0706d3b01c1703c0709c0b01ce30180702c1b01c180300703c0401c2302c071ac0f01c0b078070fc2a01cdb1ec0705c0b01c0f71c0702c0201c0e03c0712c1a01ddf02c070282301c0b05c0703c3f01c2729c070800b01c170180702c2f01cd75ac0706c0401c0f02c070504b01c0b03c0721c1701c2614c070bc0b01c0630c0702c0c01d0708c070700f01c57)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_26624 : ∀ i, 26624 ≤ i → i < 26880 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 26624) (count := 256) (packed := 0x1ccf02c0712c0f01c0b0080706c1401c2332c070080b01c0f0280702c1b01c3203c070501701c0a02c070880401c0b15c0703c4b01c53010070280b01c1b0180702c6b01c0a070070fc2f01c0f02c0708c1401c0b03c0738c1c01c17038070580b01c060100702c2701c0e0080706c0f01c0a02c074bc1701c0b08c070181b01c0f33c0705c0b01c1003c0702c0201c230580745c0401c2702c0703c5301c0b05c070180f01c0a56c070500b01c1706c0702c0801c0f030070282301c2f02c0735c8701c0b028070281701dcb44c0703c0b01c280500702c0f01c1051c0709c1b01c0a02c070181401c0b78c071ec3401cff03c070780b01c0408c0702c0201c170700703cc301c1602c070c80f01c0b06c070bc1401c08038070ec0b01c0f0380702d4f01c2703c0705c1a01c0202c0706d2f01c0b14c0703c2301c5709c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_26880 : ∀ i, 26880 ≤ i → i < 27136 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 26880) (count := 256) (packed := 0x180703c0b01d6706c0702c0f01c5f14c0708dc701c0c02c070681701c0b098074ac1201d3b03c0705c0b01c2715c0702c2f01c100080703c1b01c3b02c070180f01c0b05c0729c0c01c1c010070bc0b01c0f0fc0702c7701c1b03c070484b01cc302c071ec0e01c0b06c0703c1701cd70180709c0b01c1a45c0702c2301c9f078070783b01c0f02c0706c2701c0b03c0708c0c01c0805c0715c0b01c930400702c0a01c17008070ec0f01c1602c072cc7b01c0b36c0744c0801c0f08c0717c0b01d4f03c0702c3f01c1a06c0705c5701c2302c0703c0601c0b30c0714c0f01c1e27c070080b01c0a05c0702d6b01c0f0ec0760cff01c1702c070bc1b01c0b0480709c2601c3021c0703c0b01c060380702c0f01c3b29c070082701c1b02c0705c0401c0b030071410701c1203c0771c0b01c0a0bc0702c0801c5705c0703c10)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_27136 : ∀ i, 27136 ≤ i → i < 27392 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 27136) (count := 256) (packed := 0x81401da702c0703ddf01c0b020070fc0f01c1b24c070080b01ccb14c0702c2701c0f06c071dc7b01c1602c0751c1001c0b2cc070bc3f01c0805c0703c0b01c8f0100702c0f01c170a8070580a01c2702c0708c1b01c0b3fc0712cdb01c0a03c070200b01c1809c0702c1401c040bc0703c2201c1b02c070180f01c0b08c070680801c3f06c070580b01c0f05c0702c0801c2303c0709dd301c1702c0717d5b01c0b38c0703d2b01c0a0fc077dc0b01c6b0380702c1701c041dc070502301c0f02c0705c2f01c0b03c0724c5701c1c0380708c0b01c1b0380702c0a01c2705c070bc0f01c4b02c0714c3b01c0b080070408f01c0f09c070fc0b01c1403c0702c0c01c775fc0706c1701d1702c0703dcb01c0b12c0705c0f01c0a0bc070280b01d070180702c9301c0f35c070280a01ce302c0777c6b01c0b020070402301c17)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_27392 : ∀ i, 27392 ≤ i → i < 27648 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 27392) (count := 256) (packed := 0x1c0836c070780b01cc30ec0702c1b01c100300705c0f01c1602c070bc8f01c0b1ac07010b301c0f12c0709c0b01c1b03c0702c0a01c7b62c07048e301c1702c0703c2701c0b030070180f01c0c078070300b01c230bc0702c1701c0f0200706c1e01c6b02c0705c0401c0b020070501b01c270400703c0b01c060100702c0f01c0405c0712d2f01c7702c070403f01c0b0780708c8701c0c03c070ec0b01d8306c0702c0801c060280703c1701c9f02c070100f01c0b0780705c1601ccf08c0706c0b01c0f5ac0702c5701c0403c0753c1b01c2302c07010d701c0b32c0703c0801c170ec070e80b01c060900702d1701c1b17c0714c0a01c0f02c070181701c0b03c070402001c3b0c80705c0b01c4b27c0702c0201c1e09c071ec0f01c2f02c0706de301c0b05c071ac0c01c0f0400772c0b01c1703c0702c1401c8708c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_27648 : ∀ i, 27648 ≤ i → i < 27904 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 27648) (count := 256) (packed := 0x3c070bc3b01c2702c0705c0a01c0b4ec0703c0801c232cc0706c0b01c0a09c0702c5f01c4b05c070ec1b01c0f02c070401001c0b03c070380201c140bc070280b01c180380702d6701c1b0800709c0f01c1602c0708cc301c0b06c0705c0801c0f050070c00b01c5303c0702c0801c040ec0744da701c1c02c0703c0401c0b08c070180f01c1735c070300b01c0a0680702c2f01c0f56c070306b01c0202c070181701c0b020070381201c1b09c0703c0b01c060900702c0f01cdb06c070fc2301c0802c0727c5701c0b05c070185301dd303c0708c0b01c1721c0702c3b01c100080703c3f01c0202c071dc0f01c0b020070101701c0a4ac070300b01c0f08c0702c0c01c2f03c074bc0a01c1b02c070890701c0b51c0703c1201c1605c0732c0b01c276fc0702c9f01c1703007078a701c0f02c0778c0401c0b03c0706c23)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_27904 : ∀ i, 27904 ≤ i → i < 28160 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 27904) (count := 256) (packed := 0x5c2301c1b03c071ec0b01c0a53c0702c1401d2f06c0703c9f01d7f02c070280f01c0b0bc0756c7701c1730c070fc0b01c0f0100702cd701ccf03c0717c2801c2f02c0724c1701c0b77c0703c6b01c4b0100705c0b01c230400702c0c01c103fc0736c0401c0f02c0729c3b01c0b03c0709c0801c5306c072cc0b01c1712c0702c2301c04050070200f01d3b02c070ec0401c0b0200706c1701c0f010070780b01c3f03c0702c1b01e030980769c0e01c1602c0703c0601c0b33c0735c0f01df705c074ac0b01c1b0fc0702c2001c0f09c070200601c2302c0712c5301c0b0980723c1201ccb0d80703c0b01c2f74c0702c0f01c0e0280705c2801c3b02c0709c2301c0b1dc070101b01d0703c0714c0b01c0e05c0702c2701d8f0280703c8701c1702c070600f01c0b058070180801c57040070480b01c0f06c0702c1701c22)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_28160 : ∀ i, 28160 ≤ i → i < 28416 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 28160) (count := 256) (packed := 0x1c0f08c0709c1e01cdb02c0723c0e01c0b05c0721c0801c230100703c0b01c1715c0702c0f01c2f59c07058cb01de302c070c80a01c0b0fc070281701c0803c071ac0b01c0644c0702c0801c2714c0703c1801c0c02c0708c0f01c0b0480741c1b01c7b05c0751c0b01c0f5fc0702c0801c1703c07020cf01c4b02c070bc0e01c0b08c0703c0801c3b1dc0715c0b01c2206c0702c2601c230d00705d1701c0f02c070380a01c0b03c0732c2701c1c1ec0706c0b01c1405c0702c1601c0623c070980f01c1702c0771c0401c0b24c070b03b01c0f0780708c0b01c2703c0702c1701c1b050070305301c0202c0703c0e01c0b06c070ec0f01c3f090075ac0b01cff08c0702c1e01c0f05c070302f01c8702c0706d8b01c0b0080714c1601c080fc0703c0b01c040180702c0f01c57050070281701c2602c0738c2701c0b0ec07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_28416 : ∀ i, 28416 ≤ i → i < 28672 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 28416) (count := 256) (packed := 0x20070502301c0f05c0706c0b01c2f03c0702ca701c170200708c1b01d5b02c0703c0401c0b1ec0709c0f01c1e0400744c0b01c0a33c0702cdb01c0f0c80705c2701c8f02c070102f01c0b06c070c80c01c0a0380703c0b01c2305c0702c0f01c04020070bc0401c1702c0706c2c01c0b17c0777c0a01c0a03c0729c0b01c1a0180702c1701c0409c0703c1a01c5302c0705c0f01c0b0280708dcb01c1b0bc0724c0b01c0f0180702c3201c5f03c0763c0601c1402c0709c0a01c0b0700703c5701c1e08c0730c0b01c100ec0702c2701ce312c070801701c0f02c070fc1b01c0b03c0705c0a01c2060c0753c0b01c3b1000702c2f01c06020070480f01c1b02c070182301c0b008070507b01c0f06c070bc0b01d2b03c0702d2f01c0469c070305f01c0a02c0703c1701c0b0080706c0f01c0a0100705c0b01c102cc0702c1b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_28672 : ∀ i, 28672 ≤ i → i < 28928 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 28672) (count := 256) (packed := 0x2c0201c2706c070096701c0f02c070ec2401c0b03c070389301c2309c070300b01c284bc0702c1701c181ac070500f01c0202c0705c1b01c0b070070100201c0f0100712c0b01c0e03c0702c2801cb305c07141e301c1b02c0703c1401c0b27c070600f01d1706c0738c0b01c6b0100702c3f01c0f4ec0723c1701c3b02c070287b01c0b08c0705ddf01c5f0180703c0b01c270600702c0f01c230080721c0401c2f02c0780c0601c0b09c070280c01c1703c070300b01c1b0600702c5701c3f0300703c2301c1402c070280f01c0b008077dcd701d6b0600705c0b01c0f0100702c0a01c1003c0706c0601c0202c0736c2701c0b05c0703c1b01c0212c070300b01c1708c0702c1c01c04028075fc0e01c0f02c070381a01c0b03c070881701c270500727c0b01c5706c0702cb301c040bc070fc0f01d8302c0717c0a01c0b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_28928 : ∀ i, 28928 ≤ i → i < 29184 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 28928) (count := 256) (packed := 0x1c0b44c0762c2301c3b0380714c0b01c0f12c0702c2f01c0603c0708c1701c6b02c07040a701c0b53c0703d4701c3f17c070bc0b01c2c0380702c8701dd309c0706c0601c0f02c0741d1701c0b03c070501b01c170fc070200b01c230180702c0c01c060200778c0f01c5f02c0709c1701c0b14c070ec9f01c0f0180705c0b01c1a03c0702c2301c2f0780729c0a01c7b02c0703d8301c0b05c0708c0f01c200280706c0b01c170180702d2b01c0f1600733c1b01c2702c070405701c0b0ec070401701c2008c0703c0b01c0a09c0702c0f01c1b1dc07009f701c2302c070bc5f01c0b06c071acc301c0803c070200b01d3b0100702ccb01c170500703c2801c2802c0706c0f01c0b050070105301c16038070580b01c0f0bc0702ce301c7703c0705c0601c5702c070683b01c0b0500703ccf01c1b21c070480b01c9f05c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_29184 : ∀ i, 29184 ≤ i → i < 29440 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 29184) (count := 256) (packed := 0x880702c0f01c7b08c070201b01c4b02c070fc1701c0b15c070bc2701c2303c0705c0b01c100680702c1e01c1b29c0703cd701cb302c070180f01c0b05c0736c0c01cc3010070780b01c0f0ec0702d8b01c0603c070086b01c0202c0706c0401c0b09c0703c1701c12038073fc0b01c2f0280702c9301d2b020070c15b01c0f02c0715c1401c0b03c070188f01c1b05c0709c0b01ca70680702c0201c1706c0751c0f01c7702c070382701c0b0fc075ac0a01c0f38c0735c0b01c2203c0702c5f01d7f0080705c2301d6702c0703c1b01c0b020070280f01c270600708c0b01c0405c0702d0701c0f028071ec1001c1702c070500601c0b028070fc1201c0206c0703c0b01dbf08c0702c0f01c0407007008b301c3a02c0705c5301c0b1ac0706c3f01c4b03c0721c0b01c930400702c1b01c0a05c0703c2701ccb02c070600f)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_29440 : ∀ i, 29440 ≤ i → i < 29696 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 29440) (count := 256) (packed := 0x3c0401c0b008070a00f01d5b0180723c0b01d1715c0702dbf01c0f0fc0708c0401c0202c0709c1b01c0b5ac0733c1e01c1405c0703c0b01c4b0bc0702c0f01c1760c0727c3b01c1b02c071ace301c0b028070400801c2f03c070a80b01c230380702c2a01cd712c0703c0401c2702c0721c0f01c0b0300706c0c01c260400715c0b01c0f05c0702c1b01e0f03c070582f01c1702c070402e01c0b0300703c5f01e0324c070480b01c1b0100702c1701c060ec0709c5701c0f02c0705c7701c0b03c0712c8701c0a08c070300b01c101ac0702d8f01c3b05c0706c0f01c2302c070381a01c0b0bc070381b01c0f018074bc0b01c0a03c0702c0c01c274ac0732c1701c2f02c0703c2301c0b0200705c0f01c6b09c070200b01c8f06c0702c3b01c0f050074ec5301c0202c0744c0a01c0b048070500801c170380703c0b01c06)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_29696 : ∀ i, 29696 ≤ i → i < 29952 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 29696) (count := 256) (packed := 0x1c1b0600702c4b01c5f08c0705c0f01c1402c0735cdb01c0b09c070180801c0f0bc070700b01da703c0702c1201c220a00706c0401c1702c0703c0401c0b0ec076fc0f01c8f32c0709c0b01c3f0780702c1701c0f008070200a01c9f02c0705c2701c0b30c070681201d1333c0703c0b01ce306c0702c0f01c1405c0715c5f01c0202c07011c701c0b08c071dc0801c2703c0706c0b01c1014c0702c0a01c2380c0703c1701ca702c0759c0f01c0b0280705c5701c874bc0717c0b01c0f27c0702c0a01c1b03c074ac2301c5302c070ec9301c0b06c0703c0201c174ec0708c0b01d8b0100702c3f01c2f7dc0712c2701c0f02c0706c1701c0b03c070280201c300880705c0b01c1808c0702c1401cff008070200f01c1602c0763c4b01c0b05c070902f01c0f018070080b01c1703c0702c5301c3f06c070a01401c3b02c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_29952 : ∀ i, 29952 ≤ i → i < 30208 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 29952) (count := 256) (packed := 0x2c0705d6b01c0b0bc0703c2301c0215c071dc0b01c0a0380702c0801c1b05c0708c8f01c0f02c07060cf01c0b03c070fc4b01c7b1ac070780b01c1009c0702c0201c0453c0772c0f01c2002c0706c0601c0b21c0705c3f01c0f040070ec0b01c2303c0702d4701c0463c0709c0401c1202c0703c0401c0b030070bc0f01c171ec070700b01c040780702c2301c0f06c070480a01c2002c0717c1701c0b0f00708c0201c3f0ec0703c0b01c060380702c0f01c270bc070501e01c4e02c070101b01c0b05c070197f01c3b03c0736c0b01c170400702c9f01c530280703c1801c1b02c070880f01c0b2cc070181701c7706c0777c0b01c0f0280702c6b01c2803c070201a01c1202c070d82301c0b17c0703c2701d4f05c070fc0b01c570280702c1b01c1738c070bc0601c0f02c070100e01c0b03c070ed1701d2f068071ac0b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_30208 : ∀ i, 30208 ≤ i → i < 30464 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 30208) (count := 256) (packed := 0x9c0b01c060880702c0201c2f08c0703c1e01c3f02c070500f01c0b24c070380a01c1741c070780b01c0f1dc0702c0801c0a03c070203601c1b02c0760c1701c0b0300703c2f01c2706c0705c0b01ccb29c0702c1201c3b23c070084b01c0f02c0708c0a01c0b03c0706d5b01c0245c0783c0b01c173fc0702c1b01c0a35c0762c0f01c1402c070fc0601c0b08c0709c1701c0f6fc070200b01c1b03c0702c3b01c23030070f02701c0202c0703c3f01c0b14c070780f01c2f05c070200b01c320380702de301c0f0780706c2301dc702c0724c0401c0b0800751c1b01c080880703c0b01c5312c0702c0f01c2e09c0705c2f01c0a02c077dc1801c0b36c0730d2f01cd703c070700b01c0405c0702d3b01c0e0080703c1a01c1702c0709c0f01c0b0fc070182601c5f0280706c0b01c0f0100702c1701c0a03c070501b01c87)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_30464 : ∀ i, 30464 ≤ i → i < 30720 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 30464) (count := 256) (packed := 0x1c0802c071ec4001c0b05c070182301c080100703c0b01c170280702c0f01c060300706c5301d1302c074ac2f01c0b070070781701c0a03c070280b01c1a0100702c1c01c060280703c9301c0a02c070ec0f01c0b38c0712ca701c0a05c070580b01c0f06c0702e0f01c1703c070500401c1202c0715c0e01c0b5fc0703c0a01c0209c0706c0b01c8772c0702c2301c2c0fc0705c1b01c0f02c0708a0301c0b03c0708cdb01ccf038070280b01c0605c0702c1601c1b030070080f01c1702c0729c2401c0b06c070102701c0f08c0769c0b01cc303c0702c1701c1821c070fc0401c2302c0703c2201c0b59c070180f01c5371c070bc0b01c270280702df701c0f05c070483b01c5f02c070502301c0b09c070280801c1b0500703c0b01c1a0600702c0f01c0406c070ec1701c0a02c070281801c0b1ec0705c0c01cb303c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_30720 : ∀ i, 30720 ≤ i → i < 30976 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 30720) (count := 256) (packed := 0x5c070080b01c1803c0702c1c01c1708c0723c2f01c0a02c0703c0a01c0b06c070380f01c230ec070200b01c1a0380702c5301c0f0200705c1001d6b02c0706c0e01c0b0080709c2a01c3b36c0703c0b01c0a05c0702c0f01c0e020071dc2701c1702c0708c2801c0b0bc0759c2a01c1b03c0715c0b01c0424c0702c1701d3b06c0703c0e01c2f02c0705c0f01c0b08c070783b01c08150070080b01c0f0600702c0c01c2303c0730c5701dcb02c070881b01c0b0200703d0701c9f44c070280b01c3f23c0702c3e01ca714c0721c1701c0f02c0709ccb01c0b03c0705c2a01c0206c0708c0b01c5f0fc0702c2701c0a1dc070480f01d4702c070100401c0b0ec0706c1201c0f74c070c00b01c4b03c0702c1b01c570bc07020ff01c2702c0703c1701c0b048070880f01c0c0380705c0b01c1b09c0702c3201c0f12c070218f)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_30976 : ∀ i, 30976 ≤ i → i < 31232 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 30976) (count := 256) (packed := 0x74c0a01c0f02c071ac1b01c0b03c0735c2301ce3018070bc0b01c0e45c0702c1701c271ec0708c0f01c1b02c0705d7f01c0b078070413b01c0f06c070080b01e1b03c0702c0801c8f05c0724c0401c0202c0703d2f01c0b0fc0706c0f01c1c53c070580b01c2362c0702c1b01c0f0080714c1701c1202c070101401c0b3fc0705c2701c1c0400703c0b01c1b0ec0702c0f01c180c0070081801e0302c070414701c0b33c0708c2f01c1703c0712c0b01c272cc0702c0801c2c0480703c1801c7702c070bc0f01c0b09c070181b01c6b08c0705c0b01c0f14c0702c4b01c1a03c070481e01c2302c070380a01c0b05c0703c0801c2030c0709c0b01c1706c0702c0201cdb008070287b01c0f02c070102301c0b03c070401701c2f35c0706c0b01cb30600702c0c01d83030071700f01d4f02c070109f01c0b0080771c5f01c0f)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_31232 : ∀ i, 31232 ≤ i → i < 31488 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 31232) (count := 256) (packed := 0x1c0a15c0741c0b01c0f0180702c2801c2203c0706c1701c0202c07019d301c0b0800703c1b01c23028070200b01c0486c0702c0201c140bc070583f01c0f02c070180a01c0b03c070385301c1783c0730c0b01c2f06c0702d5b01c8709c070200f01c0802c0708c1701c0b17c0715c0a01c0f29c0705c0b01c9303c0702c7b01c6b020070501b01c3f02c0703c2f01c0b05c070280f01c0280c070200b01c170380702c2701c0f048070bc0401d1702c074ec0a01c0b06c070381701c140500703c0b01c0e38c0702c0f01c06030070502301c2702c0706c7701c0b0080732c2601c0803c0708c0b01c9f09c0702dcb01c170ec0703d6b01c2002c070fc0f01c0b4ac070384b01c1b060070200b01c0f08c0702c0201c3b03c0705c5f01cff02c071dc3f01c0b0480703c0c01c0a23c0756c0b01c0a05c0702c2f01c0605007)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_31488 : ∀ i, 31488 ≤ i → i < 31744 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 31488) (count := 256) (packed := 0x15c070298b01c2002c070281701c0b06c070102301c1403c0705c0b01e1f0bc0702c1e01cc332c0703c0a01c0202c0706c0f01c0b05c070ec2701c2f27c070080b01c0f0280702ddf01c0603c070480401cdb02c070285301c0b23c0703c1701c1b050070480b01c234ec0702d4f01c1806c070282f01c0f02c07010a701c0b03c073fc0a01c5f05c0714c0b01c7b1580702c2301c172cc070080f01c0202c0721c1b01c0b12c0708da701c0f59c0709c0b01c8f03c0702c6b01c0451c0705c0e01c1b02c0703c2701c0b0bc074ac0f01d7f06c0760c0b01c0a05c0702c2001c0f0480729c1a01c1702c0738c3b01c0b14c0706c8701c270180703c0b01cd70880702c0f01cb30fc070201a01c5702c0705c2301c0b058070880801d8f03c0733c0b01c1b0b80702c3001c2405c0703c4b01c0c02c0717c0f01c0b1dc0709c02)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_31744 : ∀ i, 31744 ≤ i → i < 32000 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 31744) (count := 256) (packed := 0x100f01c7b0bc0778c0b01d4f0ec0702c2001c0f08c0712c0401c1b02c070409301c0b07807018d701c2305c0703c0b01c3b60c0702c0f01c170480783c8701c1602c0709c4b01c0b0080706c1601c3f03c070080b01dd30180702c1b01c100300703c5301c5f02c0708c0f01c0b02007040c301dbf0fc070bc0b01c0f05c0702cdb01ce303c07028b301c1702c070108f01c0b08c0703c4601d07060070ec0b01c4b09c0702c1701c230300706c1a01c0f02c0705c1001c0b03c070601b01c4e1dc070fc0b01c040500702c0801c2f05c0709c0f01c9302c070385f01c0b0200769c0a01c0f0ec0708c0b01ca703c0702c2601c0e050072cc1701c0802c0703c0a01c0b0300705c0f01c3b0100706c0b01c2208c0702c0201c0f008077dc1b01d2f02c070bc0401c0b0080712c0801c1709c0703c0b01c3f21c0702c0f01c1b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_32000 : ∀ i, 32000 ≤ i → i < 32256 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 32000) (count := 256) (packed := 0x1c0e0080705c0f01c2f02c0751c0601c0b69c0723c1b01c0f0180738c0b01c2703c0702c3401c0436c0708c0401c1702c0703e0f01c0b09c070280f01c020100712c0b01c5f06c0702c1701c0f24c070481e01c0c02c0705c3f01c0b028070bc1401c0a4ac0703c0b01c2327c0702c0f01ddf05c070301b01c1e02c070382701c0b21c075fc1201c0803c070080b01c770380702c2301c1b0bc0703c1701c2802c0714c0f01c0b06c0705c7b01c270100763c0b01c0f0380702c5f01c1a03c070700e01c1c02c0706c0601c0b0fc0703c0c01c1708c070700b01c0e0180702c3b01c1e1ac070712f01c0f02c070501701c0b03c0709d1301c1b12c0705c0b01c040500702c1201c5706c070bc0f01c0a02c070b02301c0b05c070fccf01c0f088070280b01c1703c0702ccb01d6b0500727c0401c3002c0703c1b01c0b15c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_32256 : ∀ i, 32256 ≤ i → i < 32512 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 32256) (count := 256) (packed := 0x6c0703c0801c0c0500735c0b01d6712c0702c2701c3f05c0753cc301c0f02c0706c7b01c0b03c070102f01c2378c074ac0b01c0444c0702c0201c0a0fc070a80f01c2702c070bd5b01c0b0a00705c0a01c0f018070800b01ccf03c0702c0801c0606c0715c0a01c3402c0703c3b01c0b0200721c0f01c17010070500b01c180bc0702c9f01c0f77c0709d0701c1402c070ec1701c0b08c070184b01c2f0780703c0b01c040600702c0f01c230980714c3f01c1b02c070180601c0b05c070b84401c1c03c070280b01c170280702ce301c270800703c2301c6b02c072cc0f01c0b62c0706c1701c0209c0708c0b01c0f32c0702c1b01c4b03c070208f01c3b02c070100401c0b1ec0703c0a01cc305c070480b01c1b08c0702c0201c170580756c0601c0f02c07010ff01c0b03c0741c2701c93050070080b01c1415c0702e1b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_32512 : ∀ i, 32512 ≤ i → i < 32768 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 32512) (count := 256) (packed := 0x2c1401c5f0280703c0401c1b02c070680f01c0b0500733c2301c1706c0709c0b01c0f0280702c8f01d4703c0708c7701c7b02c0762c1701c0b12c0703c0c01de30400705c0b01d8f1ac0702c1b01c93030070281401c0f02c070100e01c0b03c0715c0801c270bc070500b01c1759c0702c1401d2f050071dc0f01c0802c0723c0a01c0b0080736c1701c0f3fc070780b01e0303c0702c2301c0a27c0706ca701c0802c0703c0401c0b24c0708c0f01c1205c0717c0b01c870680702c2f01c0f008070502701c1602c070900a01c0b4ec0745c3b01c0208c0703c0b01c0406c0702c0f01c4a0280705c2201c2302c076fc1001c0b51c070edc701c1203c0706c0b01c5705c0702c3f01c0409c0703c1b01c1702c071ec0f01c0b008070418301c4b14c0787c0b01c0f17c0702c1701c1b03c0732c0401c0202c0705c0601c0b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_32768 : ∀ i, 32768 ≤ i → i < 33024 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 32768) (count := 256) (packed := 0x1c0b05c070881b01d170280703c0b01c1709c0702c0f01c3b08c070080401c0c02c070900e01c0b008070181701c2303c070200b01c4b06c0702d2f01c6b56c0703c0601c0202c070180f01c0b0bc070fcb301c0a05c0706c0b01c0f23c0702c3b01c1703c070301b01c2f02c0708c0e01c0b35c0703c3f01c0832c0724c0b01d2b5ac0702c0201c1b5fc0705c0a01c0f02c0717c5301c0b03c0772c0c01c0809c070480b01c2205c0702c1e01c230480777c0f01c1702c0706da701c0b020070bc6b01c0f0880714c0b01c0403c0702c1701c5a058070282301c7702c0703c0601c0b030070b80f01c1b0fc0708c0b01c3b0180702c1c01c0f05c0721c0601c5702c071ac0a01c0b17c070180a01ca70100703c0b01c2708c0702c0f01e1b41c070501701c1202c070101b01c0b09c0705c0c01c0a03c070fc0b01c0e0f007)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_33024 : ∀ i, 33024 ≤ i → i < 33280 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 33024) (count := 256) (packed := 0x3c0702c4b01c1714c070a01401c1402c0703ccf01c0b1dc070100f01c27038070300b01ce371c0702c0201c0f0500705c0401c3f02c070405f01c0b020074eccb01c1b2cc0703c0b01c2805c0702c0f01c2f06c070200601c1702c0715cdb01c0b0200709de301c9f03c070080b01c230380702c1701c0a0480703c2701c3b02c0705c0f01c0b0200730c2f01c0812c073fc0b01c0f53c0702c2301d1303c070085301c1b02c070bc1401c0b0280703ca701cb306c071ac0b01c060100702c1201c0e09c070081701c0f02c070383f01c0b03c0705d8f01c2608c070500b01d6b0bc0702c1b01c7b17c070ec0f01c2302c0709c7701c0b098070281201c0f87c070080b01c1b03c0702c2701c0486c070094701ccf02c0703c1701c0b070070100f01c5f0180705c0b01c100680702cff01c0f0ec0706c2f01c2702c071dce3)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_33280 : ∀ i, 33280 ≤ i → i < 33536 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 33280) (count := 256) (packed := 0x12c1001c0b03c0783df701c3b06c070080b01c1414c0702c1701c2208c070580f01c0202c0705c6b01c0b0200706c4b01c0f0400753c0b01c2f03c0702c1b01c2705c070201401c5302c0703c1a01c0b0200717c0f01cd709c0715c0b01c1b0500702c1601c0f008071ac1701d0702c0708c2f01c0b0580705c7701c020100703c0b01ccb4bc0702c0f01c3f0080706c5701c0a02c070181001c0b08c070101b01c1703c072cc0b01c221ec0702c5301c230fc0703c0e01c2802c070180f01c0b0ec071dc1601c140bc0705c0b01c0f06c0702c0201e2b03c0724c2301c0802c0714c9f01c0b05c0703c1601e1f1ac0706c0b01c170180702c1e01c57008070fc1b01c0f02c070400601c0b03c0756c1701d8b0680709c0b01d8308c0702c2f01c1b030070080f01c0c02c075fc2701c0b06c070789301c0f05c070bc0b01c18)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_33536 : ∀ i, 33536 ≤ i → i < 33792 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 33536) (count := 256) (packed := 0x1c0f0bc0702c1201c1403c070501701c0202c070a00a01c0b0200703c2301c2f0fc070780b01c0e06c0702c1401c0459c0708c2701c0f02c070880e01c0b03c070680801c170280706c0b01c8f0ec0702c9301c530300715c0f01da702c070181701c0b45c070b01601c0f63c0705c0b01c2303c0702d8301c1b09c07029bf01c0a02c0703c0601c0b05c070400f01ccf060070200b01c170380702c2301c0f1ac070994f01c0802c0706cc301c0b0bc0708c1701c4b0280703c0b01cdb0400702c0f01c0e070070080e01c2f02c0721c0a01c0b030070184401c1b03c070ec0b01c3f12c0702c0201c1706c0703c0a01c2302c070100f01c0b27c0738c8f01dcb018070080b01c0f09c0702c1e01d6703c0705c0401c1e02c0744c1b01c0b74c0703c8701c770ec0729c0b01c0605c0702c1401cff4ec0709c0401c0f02c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_33792 : ∀ i, 33792 ≤ i → i < 34048 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 33792) (count := 256) (packed := 0x2c0706c1701c0b38c070a14701ccb03c0705c0b01df70a00702cb301c1408c0703c0401c9302c070d80f01c0b05c071ec0801c1b5ac070a00b01c0f0180702c2f01d4f03c070283b01c0c02c0733c0401c0b1ac0703c1701d13018070bc0b01c531dc0702c0201c0a4ac070ec8701c0f02c0708c1b01c0b03c070107b01c0a05c0723c0b01c2717c0702c5701c17020070500f01c1b02c073fc1a01c0b08c0701a2b01c0f06c076fc0b01c7703c0702c0a01c230ec0705c0401c1602c0703cd701c0b0200706c0f01c0a29c0709c0b01c0a05c0702c1b01c0f020070302301c1702c070b02701c0b008070102f01c1e0380703c0b01c1b0380702c0f01c060500741c0601d5b02c0705ccb01c0b12c070189f01c2703c070c00b01c1e08c0702c3b01d2b05c0703c1401c0a02c070b80f01c0b23c0724c1b01c3f018070200b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_34048 : ∀ i, 34048 ≤ i → i < 34304 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 34048) (count := 256) (packed := 0x480b01ca71ac0702c0201c0f2cc070316701c3a02c070400a01c0b7dc0706c2301c0805c0703c0b01c060500702c0f01c1709c0708dd301c1402c070600601c0b0ec070bc1601c6b03c070080b01c1b0780702cc301d070700703c3f01c8702c0709c0f01c0b17c070501601c5335c070800b01c0f05c0702c2701cb303c0706c1a01c1702c078ac5701c0b33c0703c1b01d6b36c070480b01c2f3fc0702c1701c5f020074ec0a01c0f02c0705c3b01c0b03c0708c3201c8f010070080b01c0e06c0702c7701c9f05c070280f01c1202c070ec2f01c0b1ec070511701c0f08c0706c0b01c0e03c0702c1401c0444c0709c1701c2302c0703d8b01c0b0080705c0f01c200600714c0b01c4b0780702c1e01c0f008070285f01c1602c070fc2301c0b06c070380a01c170bc0703c0b01c245fc0702c0f01c2712c0729c1001c3b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_34304 : ∀ i, 34304 ≤ i → i < 34560 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 34304) (count := 256) (packed := 0x1c7b02c07039df01c0b0580729c2701c0f45c070080b01c3f03c0702cd701c4b08c070a95b01c1702c0703d1301c0b028070380f01c230280706c0b01c270fc0702c1701c0f14c0763c1b01d8b02c0705c0401c0b09c070900801d2f4ec0703c0b01e330bc0702c0f01c1b05c072cc0a01d8302c0708c1401c0b06c070786b01c2f03c0709c0b01c1a80c0702c0a01c0a0500703c1701c0a02c0706c0f01c0b08c0705c1601c020ec0712c0b01c0f0500702c3f01c2303c070982f01e1b02c071ac0401c0b0200703c1601c17078070200b01c180600702c4b01dc706c0727c2301c0f02c071ec1701c0b03c0723c0801c5741c0705c0b01c0e6fc0702c5201c3f0280769c0f01c1e02c070501b01c0b05c0709c3b01c0f4bc0730c0b01c1703c0702c1201c0e0fc070202701c1b02c0703c7b01c0b098070ec0f01cff06c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_34560 : ∀ i, 34560 ≤ i → i < 34816 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 34560) (count := 256) (packed := 0x50070200b01c4633c0702c3201c0e05c070bc0401c0f02c0709c0601c0b03c070282301c1b17c077dc0b01c0e0400702c2701c1a06c0708c0f01c1602c070688701c0b8cc0705d0701c0f0bc0715c0b01cd703c0702c3401c3b32c071ec0401c2702c0703c1b01c0b72c075ac0f01c17010071ac0b01c2309c0702c0801c0f0a0070305701c1b02c070601701c0b87c070100801c2006c0703c0b01d470500702c0f01d170780709c7b01c0202c0724c0e01c0b05c0706c0201c1403c070bc0b01c170180702c1b01c0423c0703c0401d6702c0712c0f01c0b078070101701c0208c070fc0b01c0f0a00702c5301c2703c0736c0a01c2302c070680a01c0b71c0703c4b01ce305c0733c0b01c040ec0702c1401c170080706c1a01c0f02c0714c2301c0b03c070101b01c0a0a0070980b01c3b0100702c0c01c6b21c0705c0f)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_34816 : ∀ i, 34816 ≤ i → i < 35072 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 34816) (count := 256) (packed := 0x3c0a01cff02c0771c0f01c0b09c0706ce301c17010070080b01c0f56c0702c1b01e3703c071ac9301c0c02c070681701c0b0bc0703dbf01c230780705c0b01c1b0100702d4701d7f27c0715c2201c0f02c070ec2701c0b03c070380201d4f14c070580b01c170100702c2001da70080706c0f01c4b02c0708c3f01c0b030070e01701c0f21c0780c0b01dcb03c0702d3b01c53020070081a01cdb02c0703c2801c0b08c070bc0f01c0205c070080b01c0406c0702c5f01c0f008070301001c3b02c0730c0401c0b0e80709c0c01c0a0600703c0b01c1863c0702c0f01c930bc0705c1b01c0202c0778c0a01c0b0fc0717c0801d5b03c0708c0b01c2f05c0702c8f01c1b1ec0703c3b01c1702c0727c0f01c0b06c070280801c14010070280b01c0f08c0702c1701c1403c070ec4b01c2002c0705c2f01c0b24c0703cc301c02)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_35072 : ∀ i, 35072 ≤ i → i < 35328 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 35072) (count := 256) (packed := 0x1c770180703c0b01c1706c0702c0f01c220280712c1801c2702c070392b01c0b020070381701ca703c0706c0b01c7b09c0702d8b01c2f0200703c1b01c1202c0736c0f01c0b77c0715c0801c3b05c070080b01c0f24c0702c0201c1703c0709c9f01ccb02c070101001c0b06c0703c2f01c160400721c0b01c231ec0702c5701c060200705e0301c0f02c0706c3801c0b03c0744c3b01cc35fc070080b01c4b05c0702c2301c270a8070fc0f01c1702c0759c0a01c0b0780708cd701c0f09c070a00b01c0e03c0702c1701c1806c0717c3f01c1402c0703c0601c0b41c071dc0f01c2f08c070280b01c570100702c0201c0f05c07058a701c2302c070b81b01c0b0ec070882701c0c1300703c0b01c2e30c0702c0f01c280200745c1701c1b02c070182301c0b5ac0705c0801c2003c070480b01c2723c0702c0a01c0404807)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_35328 : ∀ i, 35328 ≤ i → i < 35584 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 35328) (count := 256) (packed := 0xbc0704a2b01c0c02c0703c2701c0b1ac0714c0f01c1b050070fc0b01c2f0600702c3b01c0f06c0705c2e01c1602c0729d0701c0b048072cc0201c230380703c0b01ccf05c0702c0f01c10058070080401c1702c070381b01c0b008070400c01c3e03c071dc0b01c2235c0702c1701c0a36c0703c5f01c1b02c0705c0f01c0b0300709c9301c1c06c071ec0b01c0f0ec0702c2a01c2803c070202701c0202c070280401c0b08c0703c1e01c530bc0717c0b01c3b0fc0702c1b01c2360c070481701c0f02c0774c0601c0b03c0705dcb01c140380741c0b01c1b0880702da701c1e09c070480f01c5702c0756c1a01c0b070070100201c0f12c0708c0b01c1e03c0702c2f01c0a0280706e0f01c0202c0703c1701c0b2cc071ac0f01c0815c0705c0b01c0408c0702c2701c0f008070480e01c3e02c070180a01c0b05c0727c1c)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_35584 : ∀ i, 35584 ≤ i → i < 35840 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 35584) (count := 256) (packed := 0x6c0801c2f010070500b01cff12c0702c1701c0a0a80709c0f01c0a02c0705c1801c0b0fc070282301c0f0180727c0b01c1b03c0702d1701ca705c0708c2f01c3b02c0703c2201c0b008070680f01c2a018070700b01c9321c0702c0801c0f0200706c1701c0202c0712c2e01c0b4ac0705c1b01dc709c0703c0b01c231dc0702c0f01e0314c070083b01c1402c0717c9f01c0b0bc070283f01c1703c0735c0b01c0606c0702c2301c403fc0703c1e01c2f02c0763c0f01c0b30c0708c2701c140280705c0b01c0f0100702c3201c1803c070301b01d4702c070294f01c0b05c0703dd301c3f08c070780b01c170180702c3401c1b0ec070081401c0f02c0721d6b01c0b03c070bc1701d830fc0738c0b01d130880702c1201c3b15c070080f01de302c0706c2301c0b020070100c01c0f05c0709c0b01c1003c0702c1c01c17)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_35840 : ∀ i, 35840 ≤ i → i < 36096 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 35840) (count := 256) (packed := 0x1c0603c070301701c4b02c07010ff01c0b0580703c3b01c1238c0706c0b01c0a0600702c2f01c0a08c0714c1b01c0f02c074ec5f01c0b03c0709c6b01c1733c070bc0b01c9f69c0702c0201c1b0200744c0f01c3f02c070501701c0b06c070402a01c0f0380705c0b01c1803c0702c2601c06030070085701d4f02c0703d4701c0b05c0724c0f01c02038070200b01c1714c0702c1601c0f09c070208701c0202c070281401c0b08c070501701c1b32c0703c0b01c040280702c0f01c2306c070084b01c5302c0709c0601c0b23c0736c2f01c2003c070700b01dbf0680702c2701c1717c0703c2301c3a02c070bc0f01c0b59c070193b01e0f2cc0708c0b01c0f1ac0702c1e01c1a03c0705c1001c1b02c070ec0601c0b15c0703c0201c4b06c070300b01c8f05c0702c5301ccb048070480a01c0f02c074bc0401c0b03c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_36096 : ∀ i, 36096 ≤ i → i < 36352 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 36096) (count := 256) (packed := 0x5fc070185301c1b03c0705c0b01cb30ec0702c5f01c2706c0703d0701c0802c070400f01c0b05c070bc2301c1609c071ac0b01c0f0b00702c0801c2203c0708c0601d2f02c070181b01c0b86c0703c1701c8f028070300b01c140380702c3f01c0a0bc0762c7701c0f02c070180401c0b03c0759c2701cdb05c070080b01c230100702c1601c17070070080f01c8702c070100401c0b0200706c0201c0f14c070ec0b01c2703c0702c1b01c3f45c0705c0a01c9302c0703c2f01c0b09c0708c0f01c0c17c070280b01c1b05c0702c3201c0f0fc070bc1801c1702c070280601c0b21c070111301e3308c0703c0b01d7f83c0702c0f01c6b0200706c0601c2302c0705c2701c0b35c070601b01c3b03c070280b01c0415c0702ca701dd305c0703c2c01c0c02c070380f01c0b020070381601c2772c070080b01c0f06c0702c0a)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_36352 : ∀ i, 36352 ≤ i → i < 36608 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 36352) (count := 256) (packed := 0x2c1b01c0f0a0070282701e1f02c070bc5301c0b60c076fc0a01c3f05c0703c0b01c1b44c0702c0f01c1708c070ec8f01c0202c071dcc301c0b32c0715c3001c2303c0714c0b01c040bc0702c1201c2e09c0703df701c1202c070600f01c0b008070381b01c2f1ac070300b01c0f05c0702c5701c9f03c070087b01c1702c0708c0401c0b0580703c1c01d2b12c070fc0b01c4c06c0702c1701c3b51c070482f01c0f02c0705cdb01c0b03c070118b01ddf3fc0706c0b01ccb8dc0702c0a01c2305c070780f01c2702c070180e01c0b0280721d6701c0f27c0756c0b01c5303c0702c3b01c1b0480712c1701c1402c0703ce301c0b06c0705c0f01c080100708c0b01c3f0a00702c0a01c0f0200709c2201c2f02c0706c4b01c0b020070182801c1729c0703c0b01cc308c0702c0f01c04020070081801d6b02c0735c1701c0b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_36608 : ∀ i, 36608 ≤ i → i < 36864 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 36608) (count := 256) (packed := 0x1c0b0ec070a00801c0f30c0706c0b01c0a03c0702cff01c561ac0721c1b01c1702c0703c3f01c0b0200786c0f01c0c0bc0774c0b01c0a0180702c1701c0f78c0708c0401c3002c0705c1001c0b06c0714c0c01d670100703c0b01c270100702c0f01d8305c070981401c0a02c0706c3b01c0b09c0745c1601ccf03c0732c0b01c2317c0702c2f01c4b38c0703c1701c0c02c070ec0f01c0b0fc0705c0c01c1b0500709c0b01c0f0180702c2301c1803c070096b01c1402c070182701c0b0200703c1e01c1777c070700b01c0e0380702cb301c0a1ec070598f01c0f02c0783c1701c0b03c070fc0201c2708c0705c0b01c0e0f00702d4f01c2f33c0730c0f01c1b02c07041c701c0b05c070283f01c0f06c0712c0b01c1703c0702c0801c1a008071ad1701c0a02c0703c2301c0b0780706c0f01c0c0d8070080b01c2201807)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_36864 : ∀ i, 36864 ≤ i → i < 37120 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 36864) (count := 256) (packed := 0x180702d0701c1a05c070580a01c0f02c07010d701c0b03c0708a1b01c77038070ec0b01c100100702c5301c9308c070700f01c2f02c0709c1b01c0b0480705c0201c0f0b8070980b01c1e03c0702c2701de34bc070fc4b01c1b02c0703c1401c0b17c0729c0f01c1706c070580b01c060380702c3201c0f0200772c3f01c2702c0708c1701c0b24c0706c0201c3b0680703c0b01d4f09c0702c0f01c5f0a8070291301c9f02c0741c1a01c0b05c0738c7701c4b03c073fc0b01c170380702c0801c230bc0703c2801c3f02c070380f01c0b030071ac1701c57050074ac0b01c0f12c0702c0a01c1803c0706c2301c0202c0723d7f01c0b0080703c1b01c1205c0708c0b01cdb27c0702c0201c1715c075ac5f01c0f02c070402f01c0b03c0763c1c01c0209c0769c0b01c0e06c0702c7b01cb329c0705c0f01c1202c070fccb)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_37120 : ∀ i, 37120 ≤ i → i < 37376 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 37120) (count := 256) (packed := 0x400f01c0b29c0732c1601c170880760c0b01c0f0600702c0201c2f03c0723c0a01c0202c070781701c0b09c0703c2301c0271c0705c0b01c3f0880702c0801c3617c0706c6b01c0f02c070180601c0b03c0712c1b01d7f69c0709c0b01c170fc0702c3b01c0e7dc0714c0f01ca702c070bc2701c0b33c070181701c0f028071dc0b01c2303c0702c0a01d135ac070280a01dbf02c0703c0401c0b030070180f01c2705c0706c0b01c060bc0702c2301c0f008070301b01c0202c0727c0a01c0b0280708c0c01c2f0100703c0b01c0e0ec0702c0f01c1b0300705c0601c4b02c070280e01c0b06c0709c2601d1703c0777c0b01c3b05c0702c8701c0a0500703c2701c1702c0706c0f01c0b12c070180201c0a1dc070080b01c0f0500702c1701c3f03c072ce1f01c8f02c0705c2301c0b0200703cdb01c1b56c070700b01c7b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_37376 : ∀ i, 37376 ≤ i → i < 37632 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 37376) (count := 256) (packed := 0x1c170100702c0f01d47098070201b01c0202c070ec0e01c0b028070fc1701c0803c0745c0b01c420680702c1e01c1b08c0703ccf01c2702c071ac0f01c0b06c070683f01c2305c070480b01c0f09c0702c4401c1703c070bc0601c5f02c0706c2201c0b0280703c5701c30018070500b01c0a4ac0702de301cc380c0705c0401c0f02c0708c0e01c0b03c078ac0a01c1b0bc070980b01c0e05c0702d2f01c1806c0753c0f01c1702c070104b01c0b08c070d80801c0f0fc070280b01c1803c0702c1701c230080756c3b01d3b02c0703c1b01c0b51c070380f01c1409c0762c0b01c7724c0702c2f01c0f05c070ec2301c1b02c070880401c0b38c070181201c6b06c0703c0b01c4b15c0702c0f01c530200787c1701cb302c070102401c0b44c0705c2701c2003c070580b01d2b08c0702c1b01ccf0ec0703c0a01d0702c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_37632 : ∀ i, 37632 ≤ i → i < 37888 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 37632) (count := 256) (packed := 0x2c0703d8f01c0b45c075fc0f01c3b0180709c0b01d6729c0702c0201c0f1dc0705c2f01c0802c070101b01c0b0080715c2301c870100703c0b01c5f05c0702c0f01c040800708c1001c1702c0730c5301c0b028070403b01c2703c070980b01c0a0100702c1701c770700703c2801c1202c0705c0f01c0b0bc0706c0201ca70780714c0b01c0f21c0702c1b01c0a03c0741ce301c2f02c070383f01c0b0280703c0c01c0274c0712c0b01c1b60c0702c2301c6b0580724c1701c0f02c073fc1001c0b03c0705cc301c160d8070080b01c570180702c4b01c0a0280706c0f01dcb02c07011bf01c0b14c070bc1b01c0f08c0733c0b01c0403c0702c7701c2809c070081401c2302c0703c1701c0b0fc071ec0f01c0a0600705c0b01c5306c0702c0801c0f0bc070298b01c0802c0709c2301c0b05c0735c6b01e1b23c0703c0b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_37888 : ∀ i, 37888 ≤ i → i < 38144 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 37888) (count := 256) (packed := 0x800b01c1b09c0702c1701c068cc070080f01c0202c0705c0e01c0b008070a0a701c0f1ac070bc0b01d2f03c0702c9301c1005c0706c0401c0202c0703c9f01c0b020070100f01c230380763c0b01c040ec0702ccb01c0f8ac070501701c1402c070285701c0b23c0705c3a01c260380703c0b01c3b06c0702c0f01c270fc070207701c0c02c0708c1e01c0b2cc0714c5f01c1703c0706c0b01d1730c0702dc701c100280703c1b01c0202c070400f01c0b08c070282f01ce30600705c0b01c0f3fc0702d2b01c1b03c070fc8701c5702c070bc7b01c0b05c0703c2701c34018070ec0b01c174bc0702c6b01c0487c070502301c0f02c0706c3801c0b03c074ec1701c9f15c0708c0b01c270bc0702c3401e4b020070080f01c0202c070180401c0b09c070600801c0f05c071ac0b01ddf03c0702c0201c1706c0736c0601c3f)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_38144 : ∀ i, 38144 ≤ i → i < 38400 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 38144) (count := 256) (packed := 0x1c3b02c0772c7701c0b0580703cd701c27088070200b01c6b32c0702c0c01c1b6fc070a0ff01c0f02c0715c1a01c0b03c070382301c17018070fc0b01e2b5ac0702c0201c060bc0708c0f01c0802c0706c1701c0b27c0709d8301c0f24c0705c0b01c2f03c0702c5301c04058070ec2701c4b02c0703e0301c0b05c070280f01c1b41c070200b01c170380702c0801c0f06c0735c0e01ccb02c0714c2f01c0b12c070501701c0a0500703c0b01c3f78c0702c0f01c0609c070bc0401c8702c070101b01c0b62c0708c0201c5703c070280b01c180fc0702c0801c1744c0703c0401c1b02c0709c0f01c0b008072cccf01c1206c0723c0b01c0f0280702c2701c0a03c0705c1a01c2302c070900401c0b21c0703c0801c020180727c0b01c2205c0702c1b01d0756c070204b01c0f02c070102301c0b03c0769c0c01c0a01807)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_38400 : ∀ i, 38400 ≤ i → i < 38656 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 38400) (count := 256) (packed := 0x3c0705c0b01c870280702c0c01c535fc0703c1001c0a02c0762c0f01c0b05c0723c1601c120400715c0b01c0f0bc0702ca701c2703c070300401c1b02c070184b01c0b0ec0703c1701c2306c070080b01c040280702d6701c7b21c0732c5701c0f02c070180401c0b03c0706c9f01c0805c074bc0b01c060680702c1b01c17030070200f01df702c0708c9301c0b058070fc2701c0f0280729c0b01c1b03c0702e0f01c181ec0705c1001c0202c0703c3b01c0b08c0756c0f01c020180753c0b01c2705c0702c0801c0f12c0706c2e01c1702c070ec1001c0b09c070601b01cb30380703c0b01dc70400702c0f01c04020070482301c2f02c0705dd301c0b15c0721ce301c3f03c0708c0b01e3706c0702cdb01c0a05c0703c1e01c2a02c070880f01c0b0480712c0a01c8f0fc0706c0b01c0f08c0702c0201c5f03c071ec17)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_38656 : ∀ i, 38656 ≤ i → i < 38912 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 38656) (count := 256) (packed := 0xfc6b01d1302c070122b01c0b0800709c0801c0205c0703c0b01c531ec0702c0f01c170c00706c2701cff02c070185f01c0b050070381b01c7703c0712c0b01c060500702ddf01d1772c0703c0601c0202c070a00f01c0b008070285701c93060070ec0b01c0f05c0702c2f01c0403c070201a01c1702c070181e01c0b0480703c5301c0227c0706c0b01c237dc0702c1701c18020070081b01c0f02c0705c8701c0b03c070a00801c1e0ec070200b01c0a0100702c2301c1b05c070080f01c1c02c070101001c0b06c0708c7701c0f040072cc0b01c3203c0702c1201c2f17c074ac1701c2702c0703d3b01c0b0580705c0f01c0208c070080b01c0409c0702c7b01c0f020070988f01c2302c078cc3f01c0b080071dc2f01c1714c0703c0b01d8f0500702c0f01ce306c0709d4f01c0a02c070bc1701c0b020070ec0201c12)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_38912 : ∀ i, 38912 ≤ i → i < 39168 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 38912) (count := 256) (packed := 0x1c0f09c070480b01c0403c0702c5f01c1b74c0771c3201c1702c0703c0601c0b06c0715c0f01c5333c071ec0b01c1e0180702c1701c0f08c0727c1001c0202c0705ca701c0b0780717c2701c230380703c0b01d832cc0702c0f01c3b05c0751cdb01c0202c0712c1001c0b41c070bd8f01c1b03c075ac0b01c271ac0702c3f01c0606c0703c1701c0802c0708c0f01c0b09c0705c4b01c1244c071dc0b01c0f0280702c3b01c1803c0729cd701d5b02c075fc1b01c0b08c0703c0c01c1717c0709c0b01c2f0780702e3701c23080070a80401c0f02c070181701c0b03c0730c2601c0c06c0705c0b01c060280702e3301c4b0fc070080f01c5f02c070502f01c0b05c0706c0c01c0f0100708c0b01c1703c0702c1b01d67050070bc0a01c1e02c0703c1401c0b14c0733c0f01c441dc0735c0b01c1b08c0702c0201c0f23c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_39168 : ∀ i, 39168 ≤ i → i < 39424 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 39168) (count := 256) (packed := 0x5c070589301c0f02c0769c1b01c0b03c070381601c0a0b0070080b01c1e0380702c0c01c0a09c0717c0f01c1b02c070a03b01c0b12c0705c2301c0f06c070280b01c0a03c0702cb301c1a29c0708c0a01c9f02c0703c5701c0b35c0706c0f01c170fc0741c0b01c0423c0702c1b01c0f008070580401c1202c070101701c0b0f00744d2f01c7b83c0703c0b01c1b0bc0702c0f01c04008077dc5301c2702c070a00601c0b05c078dccb01c2f03c070fc0b01c1709c0702c2301c930200703c4b01c3b02c076fc0f01c0b0200708c1701c081ec0721c0b01c0f0100702c1201cd703c0709c2f01ccf02c070281801c0b0780703c6b01d8b05c0778c0b01c7706c0702d7f01c17008070483b01c0f02c07019a701c0b03c0736c0801c4b4ec0706c0b01c3f0680702c8701c2730c0705c0f01d2b02c071ac2301c0b0bc0701008)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_39424 : ∀ i, 39424 ≤ i → i < 39680 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 39424) (count := 256) (packed := 0x60c2701c1763c0717c0b01c0f14c0702d3b01c0603c0706d6701c0202c070fc1701c0b0280703c1b01c0a0ec0705c0b01c2724c0702c0801c1808c070bc3801c0f02c074ac3f01c0b03c0774c0201c23090070780b01c1706c0702c1401c0412c070500f01d7f02c0727c0a01c0b32c0780c1701c0f0bc0706c0b01d4703c0702c0a01c7777c0730c1b01c0c02c0703c2701c0b070070400f01c0805c071100b01c2445c0702c5301c0f008070a1cb01e3302c070100601c0b06c070ec1201c270180703c0b01c0486c0702c0f01c233fc0705c3c01c2602c0706c0601c0b050071ec1c01c1603c070bc0b01ccb05c0702d8301c1a15c0703c2301c1702c070280f01c0b0ec0709c0c01c1b38c0708c0b01c0f0500702c1701c8703c070282701c0802c0705ccf01c0b0300703c3f01c145ac070780b01c1408c0702c0c01c2f)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_39680 : ∀ i, 39680 ≤ i → i < 39936 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 39680) (count := 256) (packed := 0x1c1b0200724c2f01c7702c0709c0a01c0b06c070681701c0c03c0715c0b01c0a0180702c2701c060fc0703cb301c0a02c0706c0f01c0b050070182301cd705c070200b01c0f0680702c0a01c1703c0708c5701c2702c071ec6b01c0b0bc0703c9301c1b8dc0736c0b01e1f09c0702e0301c0406c0705c1001c0f02c070180601c0b03c071300c01c0212c074ec0b01c2305c0702c1e01c5f0280709c0f01c1702c070681b01c0b028070100c01c0f0400732c0b01c3b03c0702c1701c57020070201001c1b02c0703d2b01c0b4bc0708c0f01c0806c070300b01c100400702c1401c0f05c0712c0401c3f02c07010db01c0b15c0706c0201d0708c0703c0b01d130400702c0f01c1e0bc070301701c2302c070104b01c0b6fc0705c0a01c0c03c070ec0b01c1b0600702c1201c8f0280703c1001d1702c070100f01c0b05007)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_39936 : ∀ i, 39936 ≤ i → i < 40192 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 39936) (count := 256) (packed := 0x9c070780f01c0a018070bc0b01cdb0600702c1401c0f53c0705c7b01c1b02c0733c7701c0b14c075ac4b01c1206c0703c0b01c9305c0702c0f01c0a08c0744c1e01c1702c070902701c0b0200706c5701c2303c070580b01c3f0280702c1701c2f0200703ca701c3e02c0705c0f01c0b030070280a01c27010070080b01c0f0fc0702c0801c4b03c070283b01cb302c0708c0601c0b36c0703c2f01d5b60c070200b01c1871c0702cc301df70580706c1701c0f02c070bc0401c0b03c0705c1b01c12040070280b01ce30b80702c0801c231ac073fc0f01d6702c070518b01c0b048070281c01c0f018070500b01c0e03c0702c3f01c0e0ec070482301c0802c0703c1701c0b020070400f01c2f92c0705c0b01c6b0180702d1701c0f09c070301b01c0a02c0717c1e01c0b05c070100c01de30600703c0b01c1708c0702c0f)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_40192 : ∀ i, 40192 ≤ i → i < 40448 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 40192) (count := 256) (packed := 0x2c1701cc30280706c0f01c2702c0705cb301c0b0700715c1b01c0f17c070280b01c2203c0702c1201c7b05c070480401d8b02c0703c8f01c0b070070ec0f01c1451c070280b01c2f06c0702c5701c0f45c0708c1701c5f02c074bc1001c0b33c0705c3f01c530380703c0b01e0329c0702c0f01c041ec070981b01c0202c072cc2f01c0b0ec070401c01c1703c0723c0b01c230100702e1b01c1b0700703c1a01dd302c070280f01c0b06c070284401c3f09c0705c0b01c0f0380702c2301d3b03c07009df01c6b02c0706c5301c0b05c0703d1301ca70bc070980b01c1712c0702c1e01c14048070090701c0f02c070903b01c0b03c070281701c1b08c0714c0b01c0456c0702c0201c0406c071ec0f01c2302c070ed2f01c0b4ac070680201c0f05c070fc0b01c2703c0702c2f01c17050070280a01c2a02c0703c1b01c0b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_40448 : ∀ i, 40448 ≤ i → i < 40704 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 40448) (count := 256) (packed := 0x1c0b06c0703c0201c0a1dc070780b01c0e0bc0702c0a01c060980769ccf01c0f02c0706d4f01c0b03c0778d2b01c170500787c0b01c3b1ac0702cff01c0408c070700f01c2002c070881701c0b0800712cc301c0f35c0705c0b01e0f03c0702c2601c4206c070302f01c2802c0703c0a01c0b05c0709c0f01c6b62c076fc0b01c170680702c1201c0f21c070302701c9302c0708c1b01c0b050070181701c120880703c0b01c040400702c0f01c0a0480792c5601c1b02c0759c3f01c0b08c070502001c8f03c0727c0b01c0a0600702c7b01c1709c0703c5301c2f02c0729c0f01c0b5ac0706c7701c0c0ec0771c0b01c0f0600702c1b01c0e03c0705c2301c0c02c0709c0401c0b12c0703c0801c3b0100708c0b01c1b05c0702c2701ccf0500763da701c0f02c070889f01c0b03c070bc0201dcb018070700b01c3608c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_40704 : ∀ i, 40704 ≤ i → i < 40960 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 40704) (count := 256) (packed := 0x8c0702cd701c1a24c0703c3b01c1b02c0715c0f01c0b05c0745c9f01c0206c070c00b01c0f30c0702c3f01c6b03c070ec3601c2002c0741dcb01c0b0c00703c1701c08018070980b01c1014c0702c1b01c2783c0708c0401c0f02c070294701c0b03c072cc1401c0205c070bc0b01c1b63c0702c4601c170ec0712c0f01c5302c070124b01c0b0280735c5f01c0f038078ac0b01c2303c0702c1e01c3b0fc0705c8f01d2f02c0703c4b01c0b38c070180f01c57028071dc0b01c0e05c0702c2301c0f32c0717d1701c1702c070608701c0b0200708c1401c140280703c0b01c2706c0702c0f01ca715c070fc4a01ddf02c0705c1001c0b09c0723c2f01c2603c0706c0b01c4b0400702c4401d7f05c0703c1b01c2302c070bc0f01c0b0e8070880201c0c36c0709c0b01c0f1ec0702c2a01c1b03c070201701ce302c0701823)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_40960 : ∀ i, 40960 ≤ i → i < 41216 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 40960) (count := 256) (packed := 0x102301c0b0ec070681b01c0a05c0703c0b01c0e0180702c0f01c17048070080601c0a02c0723c0401c0b0080709c0a01c0a03c070500b01cd706c0702c1c01cff08c0703c2701c1202c070500f01c0b78c070bc1401c2314c0706c0b01c0f05c0702c6b01c0a03c0780c1b01c1702c070183b01c0b0480703c0201c084ac070580b01c0e0100702c1701c1b09c070491301c0f02c0705c2401c0b03c070283a01c081ec0712c0b01c2f4ec0702c0201c5705c070280f01d8f02c0706d6b01c0b08c07011f701c0f060070200b01c3f03c0702c2701c2323c070081701c0202c0703c2f01c0b15c0705c0f01c1b0180729c0b01c0a0fc0702c0201c0f06c070bc2301c2702c0732c0a01c0b0200762c0a01c1721c0703c0b01c7709c0702c0f01c220080714c0e01c1e02c070601701c0b00807040b301d2b03c0705c0b01c0e)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_41216 : ∀ i, 41216 ≤ i → i < 41472 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 41216) (count := 256) (packed := 0x1c0403c0702d8f01c270300715c0e01c1702c0703c6b01c0b1ec070900f01c1609c070ec0b01e4b41c0702c1701c0f028070200e01c1c02c0705c0601c0b71c0783c2301c1b0100703c0b01c0632c0702c0f01c0605c0708c0a01c8f02c070100a01c0b0fc070602701ce303c070080b01c060bc0702c0c01d1351c0703c1701c1602c0717c0f01c0b0200705c2001c2f29c070080b01c0f0100702c1401c7703c070282c01c1b02c070180a01c0b09c0703c0c01c1706c070200b01c0a0380702c2301da7070070202f01c0f02c0712c1701c0b03c0706c3b01c021ac0705c0b01c0615c0702c1b01c04008074bc0f01c0802c070402701c0b05c070ec4b01c0f08c0721c0b01c1703c0702c8f01c9f09807009d301c2302c0703c1001c0b0bc070180f01c272cc070080b01c640180702c7701c0f60c0706cc301c2f02c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_41472 : ∀ i, 41472 ≤ i → i < 41728 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 41472) (count := 256) (packed := 0x2c0738c2301c0b03c0714dbf01dd306c070080b01ccf0a00702cdb01c3b020070bc0f01c7702c071ec5f01c0b0080705c0201c0f0100724c0b01cb303c0702c1b01e2b08c0786c3f01c0802c0703c1801c0b020070400f01c170bc070080b01c1b27c0702c3b01c0f050070202201c4b02c0709c1701c0b0080759c0801c0a0c80703c0b01c0a0e00702c0f01c061ac0706c9301c3f02c0708ca701c0b05c070a01b01c5303c070480b01c170180702c2f01c044bc0703c7701c2702c070180f01c0b08c070681701c02010070bc0b01c0f06c0702c0a01c2303c070793b01c0802c073fc0e01c0b0580703c0a01d4705c0706c0b01c3b0b80702c1c01c170300709c1b01c0f02c070fc5301c0b03c0753d7f01c5f8cc0708c0b01c3638c0702c2801c1b0780705c0f01cdb02c0777c3f01c0b06c070880201c0f0180714c0b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_41728 : ∀ i, 41728 ≤ i → i < 41984 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 41728) (count := 256) (packed := 0x480b01c0f08c0702c5f01c0403c0712c0e01c0a02c070ec1701c0b0480703c2701c0a0180705c0b01c0406c0702c0201c04008076fe1b01c0f02c070104b01c0b03c0717c2301cff0380706c0b01c1735c0702ccf01ccb1380708c0f01c2f02c070680401c0b09c0730c1701c0f23c070080b01d7f03c0702c9f01c1b14c070701001c3b02c0703de301c0b06c070600f01c8705c0709c0b01c230180702c3f01c0f29c070300401c5702c0706c2701c0b008070bce301e3717c0703c0b01dcb24c0702c0f01c8f12c0705c3b01c1c02c0736c0a01c0b7dc0708d6701c1b03c070700b01c1805c0702d5b01c3f06c0703c0601c1702c0744c0f01c0b0d0070182601c0a08c0745c0b01c0f2cc0702c1701c2403c070085301c2302c0705c1b01c0b0200703c0a01c0a040070980b01c040680702da701d2f05c070482701c0f)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_41984 : ∀ i, 41984 ≤ i → i < 42240 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 41984) (count := 256) (packed := 0x1c3202c0706c2301c0b020071dc1701c3b03c070080b01c040380702c0201cb30280703c1401e0f02c0709c0f01c0b21c070400201c1b05c0712c0b01c0f0400702c2701c1703c0762cff01d3b02c070502401c0b0200703c3b01c230e0070580b01c0680c0702c4b01c140280705d6b01c0f02c070101b01c0b03c070ec2f01c140fc0735c0b01c0605c0702c1201e6727c0724c0f01c1702c0708c3801c0b1dc071188f01c0f06c070080b01c0a03c0702c1701d0730c0709c6b01c5302c0703c0401c0b08c0706c0f01c0a010070fc0b01c5f0bc0702c1b01c0f05c071ec0601c0a02c070c80601c0b45c070289301c2f12c0703c0b01c1b0180702c0f01c2736c070081701c0802c0751c0a01c0b4ec0705e1f01c2603c0708c0b01d4f4ac0702c5301c060280703c2f01c0a02c0760c0f01c0b008070501b01c1702807)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_42240 : ∀ i, 42240 ≤ i → i < 42496 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 42240) (count := 256) (packed := 0x6c0715c0b01c2708c0702c9301c0f0bc0705c0a01e1b02c070381e01c0b09c0706d1701c081dc0703c0b01c2f05c0702c0f01cd7020070485701c1702c070fc0401c0b77c0727c2301c0c03c0709c0b01c1b0ec0702c1701c1a0800703c2c01c1202c0705c0f01c0b070070686b01c770780738c0b01c0f17c0702c0801c1003c0706c0601c1402c07018c301c0b60c0703c1b01c2714c070200b01c2369c0702c7b01c57020070081701c0f02c071ac0401c0b03c0705e3301c2a0bc070a80b01c9306c0702c2301c5344c075ac0f01ccf02c070101801c0b0fc0708ccb01c0f56c0706c0b01c0603c0702c1e01c4b2cc070301b01c2802c0703c1701c0b0f00787c0f01c0208c0705c0b01c040280702c2f01c0f078070980601c2302c070400601c0b05c070fc5f01c200ec0703c0b01c171ac0702c0f01c7b09c07008d7)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_42496 : ∀ i, 42496 ≤ i → i < 42752 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 42496) (count := 256) (packed := 0x15c0f01c3b02c0705c2301c0b0200702a6701c0f050071400b01c0e03c0702c6b01c3f05c070780401c2702c0703c0a01c0b12c070280f01c0a24c0706c0b01c5609c0702c0c01c0f08c070081701cff02c078dc1001c0b17c0705d4f01c2330c0703c0b01c870100702c0f01c1b0580709d8f01c1402c070697f01c0b06c074edd301c1703c070300b01d2f0880702c1c01c5f0200703c1401c1202c0706c0f01c0b0bc070e10701c3c0180705c0b01c0f0280702c1c01c2703c070483f01c2f02c070181401c0b05c0703c0201c1b09c071dc0b01c1715c0702c0c01c2306c07078b301c0f02c07051f701c0b03c0724c1701dc7050070580b01c0a1ec0702c0801c1a020070280f01c3f02c070501b01c0b028070bc2701c0f05c0708c0b01ccb03c0702c3b01c170280753c2201c1b02c0703c0a01c0b050070280f01c20)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_42752 : ∀ i, 42752 ≤ i → i < 43008 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 42752) (count := 256) (packed := 0x1c0821c0709c0b01c0408c0702c7701c3c028071ac5301c0f02c070502701c0b03c070380801c1772c070080b01c4b62c0702c2f01c0e06c070300f01c1202c070281701c0b0ec0714c2301c0f0680705c0b01c1003c0702c1401c0612c0708e0301c0202c0703c1b01c0b05c0777c0f01c5f1ec0727c0b01c170100702c3e01c0f4ac070202801c1b02c070381e01c0b0e80709c1701c0206c0703c0b01c230fc0702c0f01c2f0700721c2701c0802c070103b01c0b0580706c0801c0803c070700b01c0429c0702c1b01c1733c0703d4701de302c070ec0f01c0b87c0708c2f01c530400732c0b01c0f1dc0702c0a01c1803c0705c0e01c1202c070bc8701c0b0700703c1601cdb08c071ec0b01c0405c0702c3f01c2271c0706c0601c0f02c0709c0601c0b03c070601b01ca7060070500b01c770bc0702c1701d2b04807)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_43008 : ∀ i, 43008 ≤ i → i < 43264 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 43008) (count := 256) (packed := 0x80703e0f01c1402c0733c0f01c0b05c0706c1201c0a17c070300b01c0f0500702c1b01c1e03c0709c0601c0a02c070105701c0b0280703c1701c930280769c0b01c1b0600702c8701dcb08c074ac1001c0f02c0714ce301c0b03c070fc0201c2305c070ec0b01d5b53c0702c2a01c170bc0706c0f01c0a02c070780a01c0b030071ec1b01c0f09c0760c0b01c2f03c0702c0201c0e24c0705c1e01c5702c0703c1801c0b048070600f01ccb0ec0736c0b01d3b05c0702c0801c0f14c070480a01c1702c070182f01c0b08c070282701c3b15c0703c0b01c060880702c0f01c23008070bc1b01c0802c0705c0401c0b27c073fc1201df703c0730c0b01c278ac0702dbf01c1b05c0703c2301c0a02c0799c0f01c0b06c070403b01d7f0bc0708c0b01c0f0680702c0a01d1703c070301701d1302c0706cdb01c0b41c0703c14)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_43264 : ∀ i, 43264 ≤ i → i < 43520 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 43264) (count := 256) (packed := 0x682f01c2705c0703c0b01c0606c0702c0f01c17008070481001c0802c070bc0401c0b92c070504b01c0803c0706c0b01c5f0180702c0201c870ec0703c1b01c3f02c070100f01c0b33c0709c2301d8f038070200b01c0f05c0702c2601c1b03c0708c2701c1702c0724d3b01c0b06c0703c3401c2f018070280b01ce359c0702c1701c4b058070300e01c0f02c0705d0701c0b03c070380a01c574bc070080b01c230180702c3b01c2205c070080f01c0802c070fc0601c0b2cc070280c01c0f0500762c0b01e6f03c0702c2301cc306c070301701c1402c0703c3f01c0b36c0705c0f01e2b028070580b01c0e51c0702c2701c0f3fc07079e301c5302c0723c1b01c0b0bc071ac9f01c1708c0703c0b01c0e0ec0702c0f01c24048071dc3801c1b02c0786c1701c0b1ec076fc0201c2003c0705c0b01c3b09c0702c4b01ca7)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_43520 : ∀ i, 43520 ≤ i → i < 43776 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 43520) (count := 256) (packed := 0x1c06050070bccf01c1702c0703c2301c0b0200738c0f01c1b088078cc0b01c060100702c1701c0f06c0723c5701cd702c0705c3b01c0b080070385301c1409c0703c0b01c0a45c0702c0f01c2405c070084b01c7b02c070ec1b01c0b80c0756c1e01c2303c070300b01c040400702c0a01c040580703c1701c1b02c0721c0f01c0b9bc0705c2701d0706c070080b01c0f99c0702c2f01c3f03c070780401d2b02c0708e1f01c0b0580703cb301c1769c070bc0b01c270500702c1b01c9f0fc0717c1401c0f02c070101701c0b03c075fc8701c1614c0705c0b01c1b12c0702ca701c23058074ec0f01c0c02c070380a01c0b05c070101201c0f0500709c0b01c1703c0702d1301c2f0580706c2301c1402c0703c2701c0b050072cc0f01d2f27c0708c0b01c0460c0702c1401c0f38c070ec3f01c8f02c0712cd701c0b1ac07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_43776 : ∀ i, 43776 ≤ i → i < 44032 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 43776) (count := 256) (packed := 0x3c0706c1601c3f23c070300b01c0408c0702c1b01d4f1ec0729c0f01c1e02c070381e01c0b0bc0705c5701c0f0ec070500b01c1b03c0702c0201e730280751c0e01c2f02c0703c5301c0b0500712c0f01c170a0070200b01d6b0380702d6701c0f09c0706c5f01dbf02c071ac1701c0b048070101b01cc30180703c0b01c100400702c0f01c04008070280601dc702c0709c1001c0b05c070bc3b01c0203c0717c0b01c1706c0702c2701c0a0280703e2b01c0802c070600f01c0b1dc070ec1701c8777c0706c0b01c0f15c0702c2301c0403c0727c1b01c2702c070798f01c0b14c0703d2f01da705c070280b01c2f09c0702c2601c1732c073fc7b01c0f02c070101401c0b03c077dd4701cb308c0774c0b01c530fc0702c0801c100200705c0f01c2302c0706c2f01c0b008070180201c0f0280715c0b01c0403c0702c0c)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_44032 : ∀ i, 44032 ≤ i → i < 44288 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 44032) (count := 256) (packed := 0x2c0801de303c070280601c8702c0745c1701c0b0500703da701c0212c0705c0b01ca70100702c3b01c2f0200744c1b01c0f02c070292b01c0b03c070102701c1c1dc070800b01c170100702c0801c1b08c070080f01d5b02c0780c0601c0b06c070781701c0f128070980b01c2703c0702c7b01c0a0200712d0701c1202c0703c3601c0b09c0714c0f01c7705c070080b01c570ec0702cd701c0f008070081801c0202c0708c4b01c0b62c070181c01c1b71c0703c0b01c3b0bc0702c0f01c1a06c0705cc301c1e02c070102701c0b08c070fd8301c2f03c070300b01c2e05c0702c0c01c230080703e3701c1702c074ac0f01c0b17c070783f01c273fc072cc0b01c0f33c0702c1701c7b03c070502301c1b02c0705c0a01c0b0c80703c7701c5306c0708c0b01c1083c0702dd301c5f05c0715c1e01c0f02c0732e3301c0b)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_44288 : ∀ i, 44288 ≤ i → i < 44544 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 44288) (count := 256) (packed := 0x1c0b020070381701c1b03c074ec0b01c2f08c0702c0c01c4b06c0703c1001cc302c0753c0f01c0b0500729c0801c0205c075ac0b01c0f0e00702c1e01c1703c070fc1801c3b02c0709c1b01c0b0300703c2301c081ac070280b01d470400702c2701c1e0a00705c3f01c0f02c070602201c0b03c070280801c0c06c070480b01c7b05c0702c1601c040980736c0f01c1702c0714c4a01c0b30c0706c0801c0f0bc0712c0b01c2303c0702c1701c18008070ec0401c3f02c0703dbf01c0b56c070100f01c0215c078dc0b01c1b1ec0702c2301c0f05c0709e4b01c0802c070601401c0b86c0708c0201c020100703c0b01cb372c0702c0f01c140ec0706c1701ccb02c0727c0a01c0b0300705c1b01c5f03c070bc0b01c0a0880702c6b01c270200703c0401c2302c070fc0f01c0b4bc0715c1201c1709c079bc0b01c0f06c07)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_44544 : ∀ i, 44544 ≤ i → i < 44800 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 44544) (count := 256) (packed := 0x44c0702c1b01c0f1ac0705c2401c0a02c070282301c0b078070783b01ce30180703c0b01c1b05c0702c0f01c32098070202f01c1702c075fd2f01c0b09c070ec1601c4b03c070200b01c6b0fc0702c1701c1408c0703c9f01e1f02c0705c0f01c0b8ac070501b01c230280709c0b01c0f12c0702cb301c1a03c0735c0401c2602c070182701c0b0bc0703c0201c57068070080b01c8706c0702c9301c0e0c00714c1701c0f02c0708c8f01c0b03c0705c0801c2717c0706c0b01d8f36c0702c3f01c0415c0732c0f01c1202c0712c6b01c0b08c070381c01c0f010071ec0b01c0603c0702c0c01c1b21c070a27301c5f02c0703c1701c0b06c0709c0f01e330380705c0b01c1014c0702c0801c0f41c071ac2301dcb02c0706c1a01c0b05c070180201c120500703c0b01c170680702c0f01c0e0bc07028e301c5302c0762c22)
    (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem witnesses_44800 : ∀ i, 44800 ≤ i → i < 45000 → HasWitness (10001 + 2*i) :=
  witnessInterval (a := 44800) (count := 200) (packed := 0x1c2702c070180601c0b06c0705c2301e030680703c0b01c3209c0702c0f01cff2cc0708d1701c4b02c0706c0e01c0b0080751c5301c1703c070300b01c108dc0702d7f01c2f1dc0703c0e01c1602c070280f01c0b12c070187b01c1b0fc0705c0b01c0f0180702c0801c1803c070a95b01c0802c074bc0a01c0b05c0703c2f01c3a24c070500b01c1738c0702c2301c270080721c4a01c0f02c070bc1b01c0b03c0708c1701c1409c070fc0b01c0e0380702c1201c0a0480759c0f01c1b02c0741c2401c0b29c070620f01c0f05c070300b01c1003c0702dc701c177dc070084b01c2302c0703c8701c0b0080706c0f01c2f010070800b01ccf)
    (by decide) (by decide +kernel)

private theorem witnessTable : ∀ i, 0 ≤ i → i < 45000 → HasWitness (10001 + 2*i) :=
  (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals witnesses_0 witnesses_256) (joinIntervals witnesses_512 (joinIntervals witnesses_768 witnesses_1024))) (joinIntervals (joinIntervals witnesses_1280 (joinIntervals witnesses_1536 witnesses_1792)) (joinIntervals witnesses_2048 (joinIntervals witnesses_2304 witnesses_2560)))) (joinIntervals (joinIntervals (joinIntervals witnesses_2816 witnesses_3072) (joinIntervals witnesses_3328 (joinIntervals witnesses_3584 witnesses_3840))) (joinIntervals (joinIntervals witnesses_4096 (joinIntervals witnesses_4352 witnesses_4608)) (joinIntervals witnesses_4864 (joinIntervals witnesses_5120 witnesses_5376))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals witnesses_5632 witnesses_5888) (joinIntervals witnesses_6144 (joinIntervals witnesses_6400 witnesses_6656))) (joinIntervals (joinIntervals witnesses_6912 (joinIntervals witnesses_7168 witnesses_7424)) (joinIntervals witnesses_7680 (joinIntervals witnesses_7936 witnesses_8192)))) (joinIntervals (joinIntervals (joinIntervals witnesses_8448 witnesses_8704) (joinIntervals witnesses_8960 (joinIntervals witnesses_9216 witnesses_9472))) (joinIntervals (joinIntervals witnesses_9728 (joinIntervals witnesses_9984 witnesses_10240)) (joinIntervals witnesses_10496 (joinIntervals witnesses_10752 witnesses_11008)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals witnesses_11264 witnesses_11520) (joinIntervals witnesses_11776 (joinIntervals witnesses_12032 witnesses_12288))) (joinIntervals (joinIntervals witnesses_12544 (joinIntervals witnesses_12800 witnesses_13056)) (joinIntervals witnesses_13312 (joinIntervals witnesses_13568 witnesses_13824)))) (joinIntervals (joinIntervals (joinIntervals witnesses_14080 witnesses_14336) (joinIntervals witnesses_14592 (joinIntervals witnesses_14848 witnesses_15104))) (joinIntervals (joinIntervals witnesses_15360 (joinIntervals witnesses_15616 witnesses_15872)) (joinIntervals witnesses_16128 (joinIntervals witnesses_16384 witnesses_16640))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals witnesses_16896 witnesses_17152) (joinIntervals witnesses_17408 (joinIntervals witnesses_17664 witnesses_17920))) (joinIntervals (joinIntervals witnesses_18176 (joinIntervals witnesses_18432 witnesses_18688)) (joinIntervals witnesses_18944 (joinIntervals witnesses_19200 witnesses_19456)))) (joinIntervals (joinIntervals (joinIntervals witnesses_19712 witnesses_19968) (joinIntervals witnesses_20224 (joinIntervals witnesses_20480 witnesses_20736))) (joinIntervals (joinIntervals witnesses_20992 (joinIntervals witnesses_21248 witnesses_21504)) (joinIntervals witnesses_21760 (joinIntervals witnesses_22016 witnesses_22272))))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals witnesses_22528 witnesses_22784) (joinIntervals witnesses_23040 (joinIntervals witnesses_23296 witnesses_23552))) (joinIntervals (joinIntervals witnesses_23808 (joinIntervals witnesses_24064 witnesses_24320)) (joinIntervals witnesses_24576 (joinIntervals witnesses_24832 witnesses_25088)))) (joinIntervals (joinIntervals (joinIntervals witnesses_25344 witnesses_25600) (joinIntervals witnesses_25856 (joinIntervals witnesses_26112 witnesses_26368))) (joinIntervals (joinIntervals witnesses_26624 (joinIntervals witnesses_26880 witnesses_27136)) (joinIntervals witnesses_27392 (joinIntervals witnesses_27648 witnesses_27904))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals witnesses_28160 witnesses_28416) (joinIntervals witnesses_28672 (joinIntervals witnesses_28928 witnesses_29184))) (joinIntervals (joinIntervals witnesses_29440 (joinIntervals witnesses_29696 witnesses_29952)) (joinIntervals witnesses_30208 (joinIntervals witnesses_30464 witnesses_30720)))) (joinIntervals (joinIntervals (joinIntervals witnesses_30976 witnesses_31232) (joinIntervals witnesses_31488 (joinIntervals witnesses_31744 witnesses_32000))) (joinIntervals (joinIntervals witnesses_32256 (joinIntervals witnesses_32512 witnesses_32768)) (joinIntervals witnesses_33024 (joinIntervals witnesses_33280 witnesses_33536)))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals witnesses_33792 witnesses_34048) (joinIntervals witnesses_34304 (joinIntervals witnesses_34560 witnesses_34816))) (joinIntervals (joinIntervals witnesses_35072 (joinIntervals witnesses_35328 witnesses_35584)) (joinIntervals witnesses_35840 (joinIntervals witnesses_36096 witnesses_36352)))) (joinIntervals (joinIntervals (joinIntervals witnesses_36608 witnesses_36864) (joinIntervals witnesses_37120 (joinIntervals witnesses_37376 witnesses_37632))) (joinIntervals (joinIntervals witnesses_37888 (joinIntervals witnesses_38144 witnesses_38400)) (joinIntervals witnesses_38656 (joinIntervals witnesses_38912 witnesses_39168))))) (joinIntervals (joinIntervals (joinIntervals (joinIntervals witnesses_39424 witnesses_39680) (joinIntervals witnesses_39936 (joinIntervals witnesses_40192 witnesses_40448))) (joinIntervals (joinIntervals witnesses_40704 (joinIntervals witnesses_40960 witnesses_41216)) (joinIntervals witnesses_41472 (joinIntervals witnesses_41728 witnesses_41984)))) (joinIntervals (joinIntervals (joinIntervals witnesses_42240 witnesses_42496) (joinIntervals witnesses_42752 (joinIntervals witnesses_43008 witnesses_43264))) (joinIntervals (joinIntervals witnesses_43520 (joinIntervals witnesses_43776 witnesses_44032)) (joinIntervals witnesses_44288 (joinIntervals witnesses_44544 witnesses_44800))))))))

/-- Remaining prime-height witnesses for primes congruent to 1 modulo 4. -/
def H1 : Prop := ∀ p : ℕ, 100000 < p → p % 4 = 1 → HasWitness p

/-- Remaining prime-height witnesses for primes congruent to 3 modulo 4. -/
def H2 : Prop := ∀ p : ℕ, 100000 < p → p % 4 = 3 → HasWitness p

theorem main : H1 → H2 → OMA.R_oeis_a108393_R1_H2_R1.H2 := by
  intro h1 h2
  apply OMA.R_oeis_a108393_R1_H2_R1.tail_iff.mpr
  intro p hlo hp
  apply (GaussianSieve.height_iff hp (by omega)).mpr
  obtain ⟨r, hr⟩ := hp.odd_of_ne_two (by omega)
  by_cases hhi : p ≤ 100000
  · let i := (p-10001)/2
    have heq : 10001+2*i = p := by dsimp [i]; omega
    have hw := witnessTable i (Nat.zero_le _) (by omega)
    rw [heq] at hw
    exact hw hp
  · have hrs : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hrs with h | h
    · exact h1 p (by omega) h hp
    · exact h2 p (by omega) h hp

end OMA.R_oeis_a108393_R1_H2_R1_H2_R1
