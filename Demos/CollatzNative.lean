import LeanBook.Ch24

namespace Demos.CollatzNative
open LeanBook.Ch23 LeanBook.Ch24

-- BEGIN: ch23-native
theorem naive_upto_100_native : CollatzUpTo 100 :=
  checkNaive_sound 150 100 (by decide +native)

#print axioms naive_upto_100_native
-- END: ch23-native

-- BEGIN: ch24-native
theorem fast_upto_100_native : CollatzUpTo 100 :=
  checkFast_sound 150 100 (by decide +native)

#print axioms fast_upto_100_native
-- END: ch24-native

end Demos.CollatzNative
