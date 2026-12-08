CXX ?= c++
CXXFLAGS ?= -O2 -Wall -Wextra -Wpedantic
LDLIBS += -lz3 -lgmpxx -lgmp

ifneq ($(Z3_HOME),)
CPPFLAGS += -isystem $(Z3_HOME)/include
LDFLAGS += -L$(Z3_HOME)/lib -Wl,-rpath,$(Z3_HOME)/lib
endif

.PHONY: all test
all: isohedral-polycube

isohedral-polycube: polycube.cpp real_search.cpp polycube.hpp
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 polycube.cpp real_search.cpp $(LDFLAGS) $(LDLIBS) -o $@

test: isohedral-polycube
	python3 test_solver.py
