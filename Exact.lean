import Engine
open Football
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem computed :
    both 10 = (16892685077134956432626821285067206614729 + 1,
               22118931088839191026886066750466929317175259380715 + 1) := by
  native_decide
#print axioms computed
