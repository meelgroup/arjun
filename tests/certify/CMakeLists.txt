# The proof checker, in Lean, comes with Ganak. Without it the proofs are written, but not checked
find_program(CERTIFY_EXECUTABLE certify HINTS ${arjun_SOURCE_DIR}/../ganak/lean/.lake/build/bin NO_DEFAULT_PATH)
if(NOT CERTIFY_EXECUTABLE)
    message(WARNING "No certify of Ganak: the certify tests will not check the proofs. Set CERTIFY_EXECUTABLE")
endif()

# VeriPB 3, gitlab.com/MIAOresearch/software/VeriPB. Without it the proofs are converted for it, but not checked
find_program(VERIPB_EXECUTABLE veripb)

# github.com/chris-ai1/model-counting-proof-language, built with: lake build check-simplify. The same without it
find_program(CHECK_SIMPLIFY_EXECUTABLE check-simplify HINTS ${arjun_SOURCE_DIR}/../model-counting-proof-language/.lake/build/bin)

configure_file(lit.site.cfg.in lit.site.cfg.in2 @ONLY)
file(GENERATE
     OUTPUT ${CMAKE_CURRENT_BINARY_DIR}/lit.site.cfg
     INPUT ${CMAKE_CURRENT_BINARY_DIR}/lit.site.cfg.in2)

add_test(NAME test-certify
        COMMAND lit ${LIT_ARGS} .
        WORKING_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}"
)
